# PMA 3A - betting against beta on 49 U.S. industry portfolios, 07/1926 - 10/2026
# run with Rscript main.R; needs only pma3a_data.RData (our file built from Ken French's data library), next to this script or in data/
# writes all tables, charts and CSVs to output/ next to the script

pkgs <- c("data.table", "sandwich", "lmtest", "knitr", "ggplot2", "scales")
new <- pkgs[!pkgs %in% rownames(installed.packages())]
if (length(new)) install.packages(new, repos = "https://cloud.r-project.org")
invisible(lapply(pkgs, library, character.only = TRUE))

# wd = folder of this script
f <- gsub("~+~", " ", sub("--file=", "", grep("--file=", commandArgs(FALSE), value = TRUE)), fixed = TRUE)  # rscript writes spaces as ~+~
if (!length(f)) f <- tryCatch(sys.frame(1)$ofile, error = function(e) NULL)
if (length(f)) setwd(dirname(normalizePath(f)))
dir.create("output/tables", recursive = TRUE, showWarnings = FALSE)
dir.create("output/figures", recursive = TRUE, showWarnings = FALSE)
set.seed(2026)


# ---- data ----
# IND.VW, IND.EW: 49 industry returns in pct (NA = missing, coded -99.99 / -999 by French); FF3, FF5, MOM: factors in pct
load(if (file.exists("pma3a_data.RData")) "pma3a_data.RData" else "data/pma3a_data.RData")
inds  <- setdiff(names(IND.VW), "date")
dates <- IND.VW$date
n <- length(dates); k <- length(inds)
stopifnot(k == 49, all(dates == IND.EW$date), all(dates == FF3$date), !anyNA(FF3[, !"date"]))

mkt <- FF3$Mkt.RF / 100                                   # market excess return, decimals
rf  <- FF3$RF / 100
rv  <- as.matrix(IND.VW[, inds, with = FALSE]) / 100 - rf  # industry excess returns (NA stays NA), VW and EW
re  <- as.matrix(IND.EW[, inds, with = FALSE]) / 100 - rf
mo  <- format(dates, "%Y-%m")
cat("data:", mo[1], "-", mo[n], ",", n, "months; share of missing industry-months:", round(100 * mean(is.na(rv)), 1), "%\n")
cat("momentum factor available", format(min(MOM$date), "%Y-%m"), "-", format(max(MOM$date), "%Y-%m"), "\n")

# all factors on the same monthly grid (NA where a file does not cover the month)
D <- data.table(date = dates, mkt = mkt, rf = rf, smb = FF3$SMB / 100, hml = FF3$HML / 100)
D[, mom := MOM$Mom[match(date, MOM$date)] / 100]
i5 <- match(D$date, FF5$date)
D[, `:=`(m5 = FF5$Mkt.RF[i5] / 100, s5 = FF5$SMB[i5] / 100, h5 = FF5$HML[i5] / 100, r5 = FF5$RMW[i5] / 100, c5 = FF5$CMA[i5] / 100)]
stopifnot(all.equal(D$rf[!is.na(i5)], FF5$RF[i5[!is.na(i5)]] / 100))

nw  <- function(m, lag = 12) NeweyWest(m, lag = lag, prewhite = FALSE)   # NW with 12 lags throughout
skw <- function(x) { x <- x[!is.na(x)]; mean((x - mean(x))^3) / mean((x - mean(x))^2)^1.5 }
kur <- function(x) { x <- x[!is.na(x)]; mean((x - mean(x))^4) / mean((x - mean(x))^2)^2 }
sr  <- function(x) sqrt(12) * mean(x, na.rm = TRUE) / sd(x, na.rm = TRUE)
ret <- function(x) c(NA, x[-length(x)])                  # signal month t -> return month t + 1


# ---- task 1: betas and coskewness, month by month with the past 60 months only ----
# OLS beta; FP beta = 0.6 x (corr over 60m x vol_i / vol_m over 12m) + 0.4 x 1; coskew = E[e_i e_m^2] / (sqrt(E[e_i^2]) E[e_m^2])
est <- function(rx, m, win = 60, vw = 12) {
  b_ols <- b_fp <- cs <- matrix(NA_real_, nrow(rx), ncol(rx))
  for (t in win:nrow(rx)) {
    x <- rx[(t - win + 1):t, , drop = FALSE]
    ok <- colSums(is.na(x)) == 0                         # an industry needs a complete window
    if (!any(ok)) next
    x <- x[, ok, drop = FALSE]
    ms <- m[(t - win + 1):t]
    xc <- sweep(x, 2, colMeans(x)); mc <- ms - mean(ms)
    cov_xm <- colSums(xc * mc) / (win - 1)
    var_x <- colSums(xc^2) / (win - 1); var_m <- sum(mc^2) / (win - 1)
    b_ols[t, ok] <- cov_xm / var_m
    rho <- cov_xm / sqrt(var_x * var_m)
    s_i <- apply(x[(win - vw + 1):win, , drop = FALSE], 2, sd); s_m <- sd(ms[(win - vw + 1):win])
    b_fp[t, ok] <- 0.6 * rho * s_i / s_m + 0.4
    cs[t, ok] <- colMeans(xc * mc^2) / (sqrt(colMeans(xc^2)) * mean(mc^2))   # task formula: E[e_m^2] is outside the square root
  }
  list(ols = b_ols, fp = b_fp, cs = cs)
}
bv <- est(rv, mkt)    # value-weighted industries
be <- est(re, mkt)    # equal-weighted industries (betas from the EW returns)
ne <- rowSums(!is.na(bv$fp))
first <- which(ne > 0)[1]                                # first month with a complete window
cat("first beta:", mo[first], "with", ne[first], "industries; from", mo[first + 1], "returns are earned\n")
cat("eligible industries: min", min(ne[ne > 0]), "max", max(ne), "\n")
cat("corr of OLS and FP beta (pooled):", round(cor(as.vector(bv$ols), as.vector(bv$fp), use = "complete.obs"), 3), "\n")


# ---- BAB construction (FP eq. 16-17), simplified to monthly data ----
# rx: excess returns, b: betas known at the end of month t (NA = not eligible), mk: market excess return
# type "rank": rank weights; "third": equal weights in the lowest / highest third; hedge "lev": leverage legs to beta 1; "mkt": long low, short high, hedge with the market
# row t holds the weights chosen at the end of t; the return is earned in t + 1
bab <- function(rx, b, mk, type = "rank", hedge = "lev", min_n = 9) {
  nt <- nrow(rx); kk <- ncol(rx)
  r <- legl <- legh <- bl <- bh <- rep(NA_real_, nt)
  W <- matrix(0, nt, kk + 1)                              # signed beta-scaled weights, last column = market position
  for (t in 1:(nt - 1)) {
    ok <- which(!is.na(b[t, ]))
    if (length(ok) < min_n) next
    bt <- b[t, ok]; nn <- length(ok)
    if (type == "rank") {
      d <- rank(bt) - mean(rank(bt)); kc <- 2 / sum(abs(d))
      wh <- kc * pmax(d, 0); wl <- kc * pmax(-d, 0)       # each leg sums to one
    } else {
      m <- round(nn / 3); o <- order(bt)
      wl <- wh <- rep(0, nn); wl[o[1:m]] <- 1 / m; wh[o[(nn - m + 1):nn]] <- 1 / m
    }
    bL <- sum(wl * bt); bH <- sum(wh * bt)
    rn <- rx[t + 1, ok]
    rn[is.na(rn)] <- 0                                    # one case (Rubbr, 07/1943): the industry has no return next month, the position earns the T-bill rate
    stopifnot(bL > 0, bH > 0)
    if (hedge == "lev") {
      legl[t] <- sum(wl * rn) / bL; legh[t] <- sum(wh * rn) / bH
      r[t] <- legl[t] - legh[t]
      W[t, ok] <- wl / bL - wh / bH
    } else {
      legl[t] <- sum(wl * rn); legh[t] <- sum(wh * rn)
      r[t] <- legl[t] - legh[t] + (bH - bL) * mk[t + 1]
      W[t, ok] <- wl - wh; W[t, kk + 1] <- bH - bL
    }
    bl[t] <- bL; bh[t] <- bH
  }
  to <- rep(NA_real_, nt)                                 # turnover without drift, first month has none
  v <- which(!is.na(r))
  for (t in v[-1]) to[t] <- sum(abs(W[t, ] - W[t - 1, ]))
  list(r = r, legl = legl, legh = legh, bl = bl, bh = bh, W = W, to = to)
}

base  <- bab(rv, bv$fp, mkt)                              # task 2: FP betas, rank weights, VW industries, leverage
vars  <- list(base = base,
              ew    = bab(re, be$fp, mkt),                 # (a) equal-weighted industries
              third = bab(rv, bv$fp, mkt, type = "third"), # (b) equal weights in top / bottom third
              mkt   = bab(rv, bv$fp, mkt, hedge = "mkt"),  # (c) market hedge instead of leverage
              ols   = bab(rv, bv$ols, mkt),                # (d) OLS betas
              all   = bab(re, be$ols, mkt, type = "third", hedge = "mkt"))   # all four changes together
vn <- c(base = "BAB (baseline)", ew = "(a) EW industries", third = "(b) top / bottom third", mkt = "(c) market hedge", ols = "(d) OLS betas", all = "all four changes")
for (v in names(vars)) { D[, (paste0("y_", v)) := ret(vars[[v]]$r)]; D[, (paste0("to_", v)) := ret(vars[[v]]$to)] }
D[, `:=`(legl = ret(base$legl), legh = ret(base$legh))]
fs <- which(!is.na(D$y_base))[1]
cat("BAB returns:", mo[fs], "-", mo[n], ",", sum(!is.na(D$y_base)), "months; average $ long", round(mean(1 / base$bl, na.rm = TRUE), 2),
    "short", round(mean(1 / base$bh, na.rm = TRUE), 2), "(FP, U.S. stocks: 1.40 / 0.70)\n")
stopifnot(!anyNA(D$y_base[fs:n]))
# check: ex ante beta of the baseline BAB is zero by construction (leg betas scale to 1)
bx <- sapply(which(!is.na(base$r)), function(t) { ok <- !is.na(bv$fp[t, ]); sum(base$W[t, 1:k][ok] * bv$fp[t, ok]) })
cat("max |ex ante beta of BAB|:", format(max(abs(bx)), digits = 3), "\n")


# ---- regressions ----
fit <- function(y, rhs, d = D) {
  d <- d[complete.cases(d[, c(y, rhs), with = FALSE])]
  m <- lm(if (length(rhs)) reformulate(rhs, y) else reformulate("1", y), d); z <- coeftest(m, vcov. = nw(m))
  list(est = z[, 1], t = z[, 3], n = nobs(m), r2 = summary(m)$r.squared)
}
mods <- list(CAPM = "mkt", `FF3+Mom` = c("mkt", "smb", "hml", "mom"), FF5 = c("m5", "s5", "h5", "r5", "c5"))
alphas <- function(y, ctrl = NULL) {                       # monthly alphas (pct) in the three models, optionally with extra factor(s)
  rbindlist(lapply(names(mods), function(mm) {
    z <- fit(y, c(mods[[mm]], ctrl))
    data.table(model = mm, n = z$n, alpha = 100 * z$est[1], t_alpha = z$t[1], beta = z$est[2], t_beta = z$t[2],
               ctrl = if (length(ctrl)) z$est[ctrl[1]] else NA_real_, t_ctrl = if (length(ctrl)) z$t[ctrl[1]] else NA_real_)
  }))
}
perf <- function(y) {
  d <- D[!is.na(get(y))]; x <- d[[y]]
  z0 <- fit(y, character(0))
  a <- alphas(y)
  a63 <- fit(y, "mkt", D[date >= "1963-07-01"])
  data.table(mean = 100 * mean(x), t_mean = z0$t[1], vol = 100 * sqrt(12) * sd(x), sr = sr(x), skew = skw(x), kurt = kur(x),
             beta = a[model == "CAPM", beta], t_beta = a[model == "CAPM", t_beta],
             a_capm = a[model == "CAPM", alpha], t_capm = a[model == "CAPM", t_alpha], a_capm63 = 100 * a63$est[1], t_capm63 = a63$t[1],
             a_ff4 = a[model == "FF3+Mom", alpha], t_ff4 = a[model == "FF3+Mom", t_alpha], a_ff5 = a[model == "FF5", alpha], t_ff5 = a[model == "FF5", t_alpha])
}


# ---- task 2: BAB against the market ----
# market on the same months as BAB
dm <- D[!is.na(y_base)]
mk_row <- data.table(series = "Market (Mkt-RF)", mean = 100 * mean(dm$mkt), vol = 100 * sqrt(12) * sd(dm$mkt), sr = sr(dm$mkt), skew = skw(dm$mkt))
bab_row <- cbind(series = "BAB", perf("y_base"))
cat("\n== task 2: BAB vs market,", mo[fs], "-", mo[n], "==\n"); print(rbind(mk_row, bab_row, fill = TRUE)[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 3) else z)])
al <- alphas("y_base"); print(al[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 3) else z)])
fwrite(rbind(mk_row, bab_row, fill = TRUE), "output/task2_bab_vs_market.csv"); fwrite(al, "output/task2_alphas.csv")

# why is the ex post beta not zero? realized betas of the two scaled legs, and a time-varying hedge error (NMV: market vol ratio)
bl_leg <- fit("legl", "mkt"); bh_leg <- fit("legh", "mkt")
mv <- sapply(1:n, function(u) if (u > 60) log(sd(mkt[(u - 12):(u - 1)]) / sd(mkt[(u - 60):(u - 1)])) else NA)   # known at the end of u - 1
D[, lvr := (mv - mean(mv, na.rm = TRUE)) / sd(mv, na.rm = TRUE)][, mxl := mkt * lvr]
cond <- fit("y_base", c("mkt", "mxl", "lvr"))
legs_tab <- data.table(item = c("long leg (leveraged low beta)", "short leg (de-levered high beta)", "BAB = long - short"),
                       beta = c(bl_leg$est[2], bh_leg$est[2], al[model == "CAPM", beta]), t = c(bl_leg$t[2], bh_leg$t[2], al[model == "CAPM", t_beta]))
cat("\nrealized betas of the legs (ex ante both 1):\n"); print(legs_tab)
cat("conditional beta: mkt", round(cond$est["mkt"], 3), " mkt x ln vol ratio", round(cond$est["mxl"], 3), " t", round(cond$t["mxl"], 2), "\n")

# beta-sorted quintiles (like FP table 3): average excess return of five EW portfolios sorted on the ex ante FP beta
qr <- matrix(NA_real_, n, 5)
for (t in which(ne >= 10)) {
  ok <- which(!is.na(bv$fp[t, ])); q <- ceiling(5 * rank(bv$fp[t, ok]) / length(ok))
  if (t < n) qr[t, ] <- tapply(rv[t + 1, ok], q, mean)
}
for (j in 1:5) D[, (paste0("q", j)) := ret(qr[, j])]
qt <- rbindlist(lapply(1:5, function(j) { y <- paste0("q", j); a <- alphas(y)[model == "CAPM"]
  x <- D[[y]]; data.table(portfolio = c("P1 (low beta)", "P2", "P3", "P4", "P5 (high beta)")[j], mean = 100 * mean(x, na.rm = TRUE), beta = a$beta, alpha = a$alpha, t_alpha = a$t_alpha,
                          vol = 100 * sqrt(12) * sd(x, na.rm = TRUE), sr = sr(x)) }))
qt <- rbind(qt, data.table(portfolio = "BAB", mean = bab_row$mean, beta = bab_row$beta, alpha = bab_row$a_capm, t_alpha = bab_row$t_capm, vol = bab_row$vol, sr = bab_row$sr))
cat("\nquintiles:\n"); print(qt[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 3) else z)])
fwrite(qt, "output/task2_quintiles.csv")

# sub-periods and worst market months
per <- list(c("1931-07-01", "1963-06-30"), c("1963-07-01", "1985-12-31"), c("1986-01-01", "2005-12-31"), c("2006-01-01", "2026-12-31"))
sub <- rbindlist(lapply(per, function(p) { d <- D[date >= p[1] & date <= p[2] & !is.na(y_base)]
  z <- fit("y_base", "mkt", d); data.table(period = paste(format(min(d$date), "%Y"), format(max(d$date), "%Y"), sep = "-"), months = nrow(d), mean = 100 * mean(d$y_base),
    sr = sr(d$y_base), sr_mkt = sr(d$mkt), alpha = 100 * z$est[1], t_alpha = z$t[1], beta = z$est[2]) }))
cat("\nsubperiods:\n"); print(sub[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 2) else z)])
fwrite(sub, "output/task2_subperiods.csv")
dn <- D[!is.na(y_base)]
worst <- dn[mkt <= quantile(mkt, 0.05)]
cat("BAB in the worst 5% market months: mean", round(100 * mean(worst$y_base), 2), "% (market", round(100 * mean(worst$mkt), 2), "%), n =", nrow(worst), "\n")
worst_bab <- dn[order(y_base)][1:5, .(month = format(date, "%Y-%m"), bab = 100 * y_base, mkt = 100 * mkt)]
print(worst_bab)


# ---- task 3: construction choices, turnover and break-even cost ----
tc <- function(v) {                                       # break-even c: CAPM alpha of r - c x TO is zero  <=>  c = alpha(r) / alpha(TO)
  y <- paste0("y_", v); to <- paste0("to_", v)
  d <- D[!is.na(get(y)) & !is.na(get(to))]
  a_y <- coef(lm(d[[y]] ~ d$mkt))[1]; a_to <- coef(lm(d[[to]] ~ d$mkt))[1]
  cstar <- a_y / a_to
  chk <- coef(lm((d[[y]] - cstar * d[[to]]) ~ d$mkt))[1]
  stopifnot(abs(chk) < 1e-12)
  data.table(to = mean(d[[to]]), c_star = 1e4 * cstar, c_approx = 1e4 * a_y / mean(d[[to]]), a_to = a_to, mean_to = mean(d[[to]]), b_to = coef(lm(d[[to]] ~ d$mkt))[2])
}
t3 <- rbindlist(lapply(names(vars), function(v) cbind(variant = vn[v], perf(paste0("y_", v)), tc(v))))
cat("\n== task 3 ==\n"); print(t3[, .(variant, mean = round(mean, 2), vol = round(vol, 1), sr = round(sr, 2), beta = round(beta, 2), a_capm = round(a_capm, 2), t_capm = round(t_capm, 2),
                                        a_ff5 = round(a_ff5, 2), to = round(to, 2), c_star = round(c_star, 1), c_approx = round(c_approx, 1))])
fwrite(t3, "output/task3_variants.csv")
cat("\nturnover of the baseline relative to its weights: avg sum |w| =", round(mean(rowSums(abs(base$W[!is.na(base$r), ]))), 2), "\n")

# net returns for a grid of costs, same c for all strategies
cg <- rbindlist(lapply(c(0, 5, 10, 20, 50), function(cc) rbindlist(lapply(names(vars), function(v) {
  d <- D[!is.na(get(paste0("y_", v))) & !is.na(get(paste0("to_", v)))]; y <- d[[paste0("y_", v)]] - cc / 1e4 * d[[paste0("to_", v)]]
  z <- summary(lm(y ~ d$mkt)); zz <- coeftest(lm(y ~ d$mkt), vcov. = nw(lm(y ~ d$mkt)))
  data.table(variant = vn[v], cost_bp = cc, sr = sr(y), alpha = 100 * zz[1, 1], t_alpha = zz[1, 3]) }))))
fwrite(cg, "output/task3_cost_grid.csv")


# ---- task 4: coskewness ----
cb <- sapply(1:n, function(t) { ok <- !is.na(bv$fp[t, ]) & !is.na(bv$cs[t, ]); if (sum(ok) >= 9) cor(bv$fp[t, ok], bv$cs[t, ok]) else NA })
cbs <- sapply(1:n, function(t) { ok <- !is.na(bv$fp[t, ]) & !is.na(bv$cs[t, ]); if (sum(ok) >= 9) cor(bv$fp[t, ok], bv$cs[t, ok], method = "spearman") else NA })
cbo <- sapply(1:n, function(t) { ok <- !is.na(bv$ols[t, ]) & !is.na(bv$cs[t, ]); if (sum(ok) >= 9) cor(bv$ols[t, ok], bv$cs[t, ok]) else NA })
cr <- data.table(measure = c("FP beta, Pearson", "FP beta, Spearman", "OLS beta, Pearson"), mean = c(mean(cb, na.rm = TRUE), mean(cbs, na.rm = TRUE), mean(cbo, na.rm = TRUE)),
                 sd = c(sd(cb, na.rm = TRUE), sd(cbs, na.rm = TRUE), sd(cbo, na.rm = TRUE)), share_pos = c(mean(cb > 0, na.rm = TRUE), mean(cbs > 0, na.rm = TRUE), mean(cbo > 0, na.rm = TRUE)))
cat("\n== task 4: average cross-sectional correlation beta vs coskewness ==\n"); print(cr[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 3) else z)])
fwrite(cr, "output/task4_corr_beta_coskew.csv")

# coskewness factor: long the lowest, short the highest coskewness, rank weights, dollar neutral (no beta scaling)
lsr <- function(rx, s, min_n = 9) {
  r <- rep(NA_real_, nrow(rx))
  for (t in 1:(nrow(rx) - 1)) {
    ok <- which(!is.na(s[t, ])); if (length(ok) < min_n) next
    d <- rank(s[t, ok]) - mean(rank(s[t, ok])); kc <- 2 / sum(abs(d))
    rn <- rx[t + 1, ok]; rn[is.na(rn)] <- 0                # as in bab(): a missing next-month return earns the T-bill rate
    r[t] <- sum(kc * pmax(-d, 0) * rn) - sum(kc * pmax(d, 0) * rn)   # low minus high coskewness
  }
  r
}
D[, cs := ret(lsr(rv, bv$cs))]
csx <- perf("cs")
cat("\ncoskewness factor (low - high): mean", round(csx$mean, 3), "% /m, t", round(csx$t_mean, 2), " SR", round(csx$sr, 2), " skew", round(csx$skew, 2), "\n")
a_no <- alphas("y_base"); a_cs <- alphas("y_base", "cs")
t4 <- rbind(cbind(spec = "without coskewness factor", a_no), cbind(spec = "with coskewness factor", a_cs))
print(t4[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 3) else z)])
fwrite(t4, "output/task4_alphas_coskew.csv")
# skewness of the strategies and the market
sk <- rbindlist(list(
  data.table(series = "Market (Mkt-RF)", skew = skw(dm$mkt), kurt = kur(dm$mkt), min = 100 * min(dm$mkt)),
  data.table(series = "Coskewness factor", skew = csx$skew, kurt = csx$kurt, min = 100 * min(D$cs, na.rm = TRUE)),
  rbindlist(lapply(names(vars), function(v) { x <- D[[paste0("y_", v)]]; data.table(series = vn[v], skew = skw(x), kurt = kur(x), min = 100 * min(x, na.rm = TRUE)) }))))
cat("\nskewness:\n"); print(sk[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 2) else z)])
fwrite(sk, "output/task4_skewness.csv")
# the legs: which leg carries the negative skew
leg_sk <- data.table(leg = c("long leg", "short leg"), skew = c(skw(D$legl), skw(D$legh)))
# industry-level view
ind_tab <- data.table(ind = inds, b_ols = colMeans(bv$ols, na.rm = TRUE), b_fp = colMeans(bv$fp, na.rm = TRUE), cs = colMeans(bv$cs, na.rm = TRUE),
                      w = colMeans(base$W[!is.na(base$r), 1:k]), months = colSums(!is.na(bv$fp)))[order(b_fp)]
fwrite(ind_tab, "output/industry_betas.csv")


# ---- simulated-data check: known betas, known alphas ----
# 49 industries, 1200 months, constant true betas, market iid; world 1: CAPM holds (alpha 0); world 2: flat SML, alpha_i = psi (1 - beta_i)  (FP prop. 1)
# theory for the BAB built from estimated betas bhat: beta_BAB = bL_true / bL_hat - bH_true / bH_hat, alpha_BAB = psi x [(1 - bL_true) / bL_hat - (1 - bH_true) / bH_hat]
sim <- function(psi, T = 1200, N = 49, seed = 1) {
  set.seed(seed)
  b <- seq(0.4, 1.6, length.out = N)                      # true betas
  m <- rnorm(T, 0.005, 0.045)                             # market excess return
  rx <- outer(m, b) + matrix(rnorm(T * N, 0, 0.03), T, N) + matrix(psi * (1 - b), T, N, byrow = TRUE)
  e <- est(rx, m); btrue <- matrix(b, T, N, byrow = TRUE); ok <- !is.na(e$ols)
  if (psi == 0) sim_b <<- data.table(true = b, ols = colMeans(e$ols, na.rm = TRUE), fp = colMeans(e$fp, na.rm = TRUE))   # for the chart
  one <- function(bh, shrunk) {
    bb <- bab(rx, bh, m); y <- ret(bb$r); keep <- !is.na(y)
    mm <- lm(y[keep] ~ m[keep]); z <- coeftest(mm, vcov. = nw(mm))
    th <- sapply(which(!is.na(bb$r)), function(t) {
      i <- which(!is.na(bh[t, ])); d <- rank(bh[t, i]) - mean(rank(bh[t, i])); kc <- 2 / sum(abs(d))
      wl <- kc * pmax(-d, 0); wh <- kc * pmax(d, 0); tl <- sum(wl * b[i]); thh <- sum(wh * b[i])
      c(tl / bb$bl[t] - thh / bb$bh[t], psi * ((1 - tl) / bb$bl[t] - (1 - thh) / bb$bh[t])) })
    tgt <- if (shrunk) 0.6 * btrue + 0.4 else btrue
    data.table(est = if (shrunk) "FP" else "OLS", psi_pct = 100 * psi, bias = mean((bh - tgt)[ok]), rmse = sqrt(mean((bh - tgt)[ok]^2)), corr_true = cor(bh[ok], btrue[ok]),
               beta = z[2, 1], t_beta = z[2, 3], beta_theory = mean(th[1, ]), alpha_pct = 100 * z[1, 1], t_alpha = z[1, 3], alpha_theory_pct = 100 * mean(th[2, ]))
  }
  rbind(one(e$fp, TRUE), one(e$ols, FALSE))
}
sm <- rbind(sim(0), sim(0.003))
cat("\n== simulated data (bias / rmse vs the true beta; FP vs the shrunk true beta 0.6 b + 0.4) ==\n"); print(sm[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 3) else z)])
fwrite(sm, "output/sim_check.csv")
# coskewness estimator: skewed market, industry = beta x market + noise; true coskew = beta x m3 / (sigma_i x sigma_m)
set.seed(7)
b_s <- seq(0.4, 1.6, length.out = 49); Ts <- 1200
sh <- 2; m_s <- (rgamma(Ts, sh, 1) - sh) * 0.04 / sqrt(sh)     # centred gamma: sd 0.04, skewness 2 / sqrt(sh)
rx_s <- outer(m_s, b_s) + matrix(rnorm(Ts * 49, 0, 0.03), Ts, 49)
cs_s <- est(rx_s, m_s)$cs
m3 <- mean((m_s - mean(m_s))^3); true_cs <- b_s * m3 / (sqrt(b_s^2 * var(m_s) + 0.03^2) * var(m_s))
cs_chk <- data.table(corr = cor(colMeans(cs_s, na.rm = TRUE), true_cs), ratio = mean(colMeans(cs_s, na.rm = TRUE)) / mean(true_cs))
cat("coskew check: corr(est, true) =", round(cs_chk$corr, 3), " mean est / mean true =", round(cs_chk$ratio, 3), "\n")
fwrite(cs_chk, "output/sim_check_coskew.csv")
# FP check value: stock-level numbers cannot be reproduced; we check signs and orders of magnitude (see slides)


# ---- output: tables, charts, numbers for the slides ----
cols <- c(grid = "#D9D9D9", blue = "#0096D3", navy = "#002350", red = "#C8102E", grey = "#7F7F7F")
th <- theme_minimal(base_size = 11) + theme(legend.position = "bottom", legend.title = element_blank(), panel.grid.minor = element_blank(), panel.grid.major = element_line(colour = cols["grid"], linewidth = 0.3))
save <- function(p, name, w = 4.6, h = 3.5) { ggsave(file.path("output/figures", paste0(name, ".pdf")), p, width = w, height = h); ggsave(file.path("output/figures", paste0(name, ".png")), p, width = w, height = h, dpi = 200) }
st  <- function(t) ifelse(abs(t) > 2.576, "***", ifelse(abs(t) > 1.96, "**", ifelse(abs(t) > 1.645, "*", "")))
f2  <- function(x, d = 2) { z <- unname(sub("^-(0\\.?0*)$", "\\1", formatC(x, format = "f", digits = d))); sub("^-", "\\\\ensuremath{-}", z) }   # no negative zero, no names, proper minus sign in LaTeX
fa  <- function(a, t, d = 2) paste0(f2(a, d), st(t), " (", f2(t, 2), ")")     # estimate with stars and NW t
tex <- function(x, file, al = NULL) writeLines(kable(x, "latex", booktabs = TRUE, escape = FALSE, linesep = "", align = if (is.null(al)) c("l", rep("r", ncol(x) - 1)) else al), file.path("output/tables", file))

# charts
w <- D[!is.na(y_base), .(date, Market = cumprod(1 + rf + mkt), `T-bills` = cumprod(1 + rf), `T-bills + BAB` = cumprod(1 + rf + y_base))]
wl <- melt(w, "date", variable.name = "s", value.name = "w")
save(ggplot(wl, aes(date, w, colour = s)) + geom_line(linewidth = 0.6) + scale_y_log10(labels = label_number(big.mark = ",")) +
       scale_colour_manual(values = c(Market = cols[["grey"]], `T-bills` = cols[["navy"]], `T-bills + BAB` = cols[["blue"]])) + labs(x = NULL, y = "wealth of $1, log scale") + th, "wealth")
qq <- qt[portfolio != "BAB"]
mk_pt <- data.table(beta = 1, mean = 100 * mean(mkt[D$date >= min(D[!is.na(y_base), date])]))
save(ggplot(qq, aes(beta, mean)) + geom_abline(intercept = 0, slope = mk_pt$mean, colour = cols["red"], linetype = 2) +
       geom_point(colour = cols["blue"], size = 2.5) + geom_text(aes(label = c("P1", "P2", "P3", "P4", "P5")), vjust = -1, size = 3) +
       geom_point(data = mk_pt, colour = cols["navy"], size = 2.5, shape = 15) + annotate("text", x = 1, y = mk_pt$mean, label = "market", vjust = 1.8, size = 3) +
       labs(x = "realized beta", y = "mean excess return, % per month") + scale_y_continuous(expand = expansion(mult = 0.1)) + th, "sml")
va <- rbindlist(lapply(names(vars), function(v) { z <- fit(paste0("y_", v), "mkt"); data.table(variant = vn[v], a = 100 * z$est[1], se = 100 * z$est[1] / z$t[1]) }))
va[, variant := factor(variant, levels = rev(vn))]
save(ggplot(va, aes(a, variant)) + geom_vline(xintercept = 0, colour = cols["grey"]) + geom_segment(aes(x = a - 1.96 * abs(se), xend = a + 1.96 * abs(se), yend = variant), colour = cols["navy"]) +
       geom_point(colour = cols["blue"], size = 2.5) + labs(x = "CAPM alpha, % per month (95% NW interval)", y = NULL) + th, "variants")
cg[, variant := factor(variant, levels = vn)]
save(ggplot(cg[variant %in% vn[c("base", "ew", "mkt", "ols")]], aes(cost_bp, alpha, colour = variant)) + geom_hline(yintercept = 0, colour = cols["grey"]) + geom_line(linewidth = 0.6) + geom_point(size = 1.2) +
       scale_colour_manual(values = c(cols[["navy"]], cols[["blue"]], cols[["red"]], cols[["grey"]])) + labs(x = "cost per unit of turnover, bp", y = "net CAPM alpha, % per month") + guides(colour = guide_legend(nrow = 2)) + th, "costs")
ia <- ind_tab[months >= 120]
save(ggplot(ia, aes(b_fp, cs)) + geom_hline(yintercept = 0, colour = cols["grid"]) + geom_point(colour = cols["blue"], size = 1.8) +
       geom_smooth(method = "lm", formula = y ~ x, se = FALSE, colour = cols["red"], linewidth = 0.5) + labs(x = "average FP beta", y = "average coskewness") + th, "coskew_scatter")
cy <- data.table(date = dates, c = cb)[!is.na(c), .(c = mean(c)), by = .(year = as.integer(format(date, "%Y")))]
save(ggplot(cy, aes(year, c)) + geom_hline(yintercept = 0, colour = cols["grey"]) + geom_line(colour = cols["blue"], linewidth = 0.6) + labs(x = NULL, y = "corr(beta, coskewness), yearly mean") + th, "coskew_corr")
dd <- rbind(data.table(s = "BAB", x = 100 * dm$y_base), data.table(s = "Market", x = 100 * dm$mkt))
save(ggplot(dd, aes(x, fill = s)) + geom_histogram(bins = 60, position = "identity", alpha = 0.55, colour = NA) + scale_fill_manual(values = c(BAB = cols[["blue"]], Market = cols[["grey"]])) +
       labs(x = "monthly excess return, %", y = "months") + th, "skew_hist")
sl <- melt(sim_b, "true", variable.name = "est", value.name = "avg")
save(ggplot(sl, aes(true, avg, colour = est)) + geom_abline(slope = 1, intercept = 0, colour = cols["grey"], linetype = 2) + geom_abline(slope = 0.6, intercept = 0.4, colour = cols["red"], linetype = 3) + geom_point(size = 1.5) +
       scale_colour_manual(values = c(ols = cols[["navy"]], fp = cols[["blue"]]), labels = c("OLS", "FP (shrunk)")) + labs(x = "true beta (simulation)", y = "average estimate") + th, "sim_beta")

# tables
tex(data.table(` ` = c("Market (Mkt-RF)", "BAB (FP betas, rank weights)"), `Mean, \\%/m` = f2(c(mk_row$mean, bab_row$mean)), `Vol, \\%/yr` = f2(c(mk_row$vol, bab_row$vol), 1), `Sharpe` = f2(c(mk_row$sr, bab_row$sr)),
               Skew = f2(c(mk_row$skew, bab_row$skew)), `Ex post beta` = c("1", fa(bab_row$beta, bab_row$t_beta))), "tab_perf.tex")
tex(data.table(Model = c("CAPM", "FF3 + Mom", "FF5"), Months = al$n, `Alpha, \\%/m` = fa(al$alpha, al$t_alpha), `Market beta` = fa(al$beta, al$t_beta)), "tab_alpha.tex")
tex(data.table(Portfolio = qt$portfolio, `Mean, \\%/m` = f2(qt$mean), Beta = f2(qt$beta), `CAPM alpha` = fa(qt$alpha, qt$t_alpha), Sharpe = f2(qt$sr)), "tab_quint.tex")
tex(data.table(Period = sub$period, Months = sub$months, `Mean, \\%/m` = f2(sub$mean), `SR BAB` = f2(sub$sr), `SR market` = f2(sub$sr_mkt), `CAPM alpha` = fa(sub$alpha, sub$t_alpha)), "tab_sub.tex")
tex(data.table(Variant = t3$variant, Sharpe = f2(t3$sr), Beta = f2(t3$beta), `CAPM alpha` = fa(t3$a_capm, t3$t_capm), `FF5 alpha` = fa(t3$a_ff5, t3$t_ff5), TO = f2(t3$to), `c* exact` = f2(t3$c_star, 0), `c* approx.` = f2(t3$c_approx, 0)), "tab_var.tex")
cw <- dcast(cg, variant ~ cost_bp, value.var = "alpha")
tex(data.table(Variant = as.character(cw$variant), `0 bp` = f2(cw[["0"]]), `10 bp` = f2(cw[["10"]]), `20 bp` = f2(cw[["20"]]), `50 bp` = f2(cw[["50"]])), "tab_cost.tex")
tex(data.table(Measure = cr$measure, `Mean corr.` = f2(cr$mean, 3), `Sd over time` = f2(cr$sd, 2), `Share months > 0` = f2(cr$share_pos, 2)), "tab_corr.tex")
tc4 <- rbind(a_no[, .(model, spec = "without", alpha, t_alpha)], a_cs[, .(model, spec = "with", alpha, t_alpha)])
tex(data.table(Model = a_no$model, `Without factor` = fa(a_no$alpha, a_no$t_alpha), `With coskewness factor` = fa(a_cs$alpha, a_cs$t_alpha), `Loading on factor` = fa(a_cs$ctrl, a_cs$t_ctrl)), "tab_cosk.tex")
tex(data.table(Series = sk$series, Skewness = f2(sk$skew), Kurtosis = f2(sk$kurt, 1), `Worst month, \\%` = f2(sk$min, 1)), "tab_skew.tex")
tex(data.table(Estimator = ifelse(sm$est == "FP", "FP", "OLS"), `True alpha, \\%/m` = ifelse(sm$psi_pct == 0, "0", "flat SML"), `Beta RMSE` = f2(sm$rmse, 3), `BAB beta` = f2(sm$beta), `Theory` = f2(sm$beta_theory), `BAB alpha, \\%/m` = f2(sm$alpha_pct, 3), `Theory ` = f2(sm$alpha_theory_pct, 3)), "tab_sim.tex")
top <- rbind(ind_tab[1:5], ind_tab[(.N - 4):.N])
tex(data.table(Industry = top$ind, `Avg FP beta` = f2(top$b_fp), `Avg OLS beta` = f2(top$b_ols), `Avg coskew.` = f2(top$cs, 3), `Avg BAB weight` = f2(top$w, 3)), "tab_ind.tex")

# our numbers vs the papers (check values from the literature summary)
tex(data.table(Item = c("BAB Sharpe ratio", "BAB CAPM alpha, \\%/m", "Ex post beta of BAB", "Annual turnover", "Trading cost, bp per month", "CAPM alpha with vs without coskewness factor, bp/m"),
               `Paper` = c("0.78 (FP, stocks); 0.48 (NMV, VW)", "0.73 (FP); 0.24 FF5 (NMV)", "0.06 (FP)", "214\\% (NMV, average of buys and sells)", "58 (NMV, estimated total, stocks)", "33 vs 125 (SWZ, options)"),
               `Ours` = c(f2(bab_row$sr), f2(bab_row$a_capm), f2(bab_row$beta), paste0(f2(12 * t3$to[1] * 100, 0), "\\% (buys plus sells)"), paste0(f2(t3$c_star[1] * t3$to[1], 0), " (at break-even of ", f2(t3$c_star[1], 0), " bp per unit of turnover)"), paste0(f2(100 * a_cs$alpha[1], 0), " vs ", f2(100 * a_no$alpha[1], 0)))), "tab_check.tex", c("l", "l", "l"))

# numbers.tex: macro names without digits
nm <- c(nObs = nrow(dm), nFirst = mo[fs], nLast = mo[n], nInd = k, nMin = min(ne[ne > 0]), nMax = max(ne),
        mktSR = f2(mk_row$sr), babSR = f2(bab_row$sr), babMean = f2(bab_row$mean), babMeanT = f2(bab_row$t_mean), babVol = f2(bab_row$vol, 1), mktMean = f2(mk_row$mean), mktVol = f2(mk_row$vol, 1),
        babBeta = f2(bab_row$beta, 3), babBetaT = f2(bab_row$t_beta), babAlpha = f2(bab_row$a_capm), babAlphaT = f2(bab_row$t_capm),
        babAlphaFF = f2(al$alpha[2]), babAlphaFFT = f2(al$t_alpha[2]), babAlphaFive = f2(al$alpha[3]), babAlphaFiveT = f2(al$t_alpha[3]), babAlphaSince = f2(bab_row$a_capm63), babAlphaSinceT = f2(bab_row$t_capm63),
        babSkew = f2(bab_row$skew), mktSkew = f2(mk_row$skew), babKurt = f2(bab_row$kurt, 1),
        legLongBeta = f2(bl_leg$est[2]), legShortBeta = f2(bh_leg$est[2]), condT = f2(cond$t["mxl"]), condB = f2(cond$est["mxl"], 3),
        levLong = f2(mean(1 / base$bl, na.rm = TRUE)), levShort = f2(mean(1 / base$bh, na.rm = TRUE)),
        worstBab = f2(100 * mean(worst$y_base)), worstMkt = f2(100 * mean(worst$mkt)),
        corrSim = f2(sm[est == "FP" & psi_pct == 0, corr_true], 2), simBetaFP = f2(sm[est == "FP" & psi_pct == 0, beta]), simBetaFPth = f2(sm[est == "FP" & psi_pct == 0, beta_theory]),
        simAlphaFP = f2(sm[est == "FP" & psi_pct > 0, alpha_pct], 2), simAlphaFPth = f2(sm[est == "FP" & psi_pct > 0, alpha_theory_pct], 2), simAlphaZeroT = f2(sm[est == "FP" & psi_pct == 0, t_alpha]),
        simRmseOLS = f2(sm[est == "OLS" & psi_pct == 0, rmse], 3), simRmseFP = f2(sm[est == "FP" & psi_pct == 0, rmse], 3),
        csCorrFP = f2(cr$mean[1], 3), csCorrOLS = f2(cr$mean[3], 3), csFactMean = f2(csx$mean, 2), csFactT = f2(csx$t_mean), csFactSR = f2(csx$sr),
        csAlphaWith = f2(a_cs$alpha[1]), csAlphaWithT = f2(a_cs$t_alpha[1]), csAlphaFiveWith = f2(a_cs$alpha[3]), csAlphaFiveWithT = f2(a_cs$t_alpha[3]), csLoad = f2(a_cs$ctrl[1]), csLoadT = f2(a_cs$t_ctrl[1]),
        toBase = f2(t3$to[1]), toBaseYear = f2(1200 * t3$to[1], 0), toOls = f2(t3$to[5]), toEw = f2(t3$to[2]), cstarBase = f2(t3$c_star[1], 0), cstarMonth = f2(t3$c_star[1] * t3$to[1], 0), cstarApprox = f2(t3$c_approx[1], 0), cstarOls = f2(t3$c_star[5], 0), cstarEw = f2(t3$c_star[2], 0),
        cstarThird = f2(t3$c_star[3], 0), cstarMkt = f2(t3$c_star[4], 0), cstarAll = f2(t3$c_star[6], 0),
        toBeta = f2(t3$b_to[1], 3), toAlphaTO = f2(t3$a_to[1], 3), toMean = f2(t3$mean_to[1], 3))
for (v in names(vars)) { z <- t3[variant == vn[v]]; id <- c(base = "Base", ew = "Ew", third = "Third", mkt = "Mkt", ols = "Ols", all = "All")[v]
  nm <- c(nm, setNames(c(f2(z$sr), f2(z$a_capm), f2(z$t_capm), f2(z$beta)), paste0(c("sr", "alpha", "alphaT", "beta"), id))) }

# more numbers for the text
cgv <- function(v, c0, col) cg[variant == vn[v] & cost_bp == c0][[col]]
nm <- c(nm, qLowMean = f2(qt$mean[1]), qLowBeta = f2(qt$beta[1]), qLowAlpha = f2(qt$alpha[1]), qLowAlphaT = f2(qt$t_alpha[1]), qHighMean = f2(qt$mean[5]), qHighBeta = f2(qt$beta[5]), qHighAlpha = f2(qt$alpha[5]), qHighAlphaT = f2(qt$t_alpha[5]),
        qSpread = f2(qt$mean[5] - qt$mean[1]), qSlope = f2((qt$mean[5] - qt$mean[1]) / (qt$beta[5] - qt$beta[1])), mktMeanOne = f2(mk_pt$mean),
        subSRa = f2(sub$sr[1]), subSRb = f2(sub$sr[2]), subSRc = f2(sub$sr[3]), subSRd = f2(sub$sr[4]), subMktb = f2(sub$sr_mkt[2]), subMktc = f2(sub$sr_mkt[3]), subMktd = f2(sub$sr_mkt[4]),
        subAlphaB = f2(sub$alpha[2]), subAlphaBT = f2(sub$t_alpha[2]),
        worstVal = f2(worst_bab$bab[1], 1), worstMon = format(as.Date(paste0(worst_bab$month[1], "-01")), "%b %Y"), worstValMkt = f2(worst_bab$mkt[1], 1), nWorst = nrow(worst),
        netBaseTwenty = f2(cgv("base", 20, "alpha")), netBaseTwentyT = f2(cgv("base", 20, "t_alpha")), netOlsTwenty = f2(cgv("ols", 20, "alpha")), netOlsTwentyT = f2(cgv("ols", 20, "t_alpha")),
        netEwTwenty = f2(cgv("ew", 20, "alpha")), netBaseFifty = f2(cgv("base", 50, "alpha")), netOlsFifty = f2(cgv("ols", 50, "alpha")), netBaseSRTwenty = f2(cgv("base", 20, "sr")), netOlsSRTwenty = f2(cgv("ols", 20, "sr")),
        olsBetaT = f2(t3$t_beta[5]), olsAlphaFive = f2(t3$a_ff5[5]), olsAlphaFiveT = f2(t3$t_ff5[5]), olsAlphaFF = f2(t3$a_ff4[5]), olsAlphaFFT = f2(t3$t_ff4[5]), olsToYear = f2(1200 * t3$to[5], 0),
        ewBetaT = f2(t3$t_beta[2]), ewAlphaFive = f2(t3$a_ff5[2]), ewAlphaFiveT = f2(t3$t_ff5[2]),
        monthsFF = al$n[2], monthsFive = al$n[3], mktKurt = f2(sk$kurt[1], 1), babMin = f2(sk$min[3], 1), mktMin = f2(sk$min[1], 1), csFactSkew = f2(csx$skew),
        csShare = f2(100 * cr$share_pos[1], 0), csSd = f2(cr$sd[1]), csCorrSpear = f2(cr$mean[2], 3),
        csAlphaFFWith = f2(a_cs$alpha[2]), csAlphaFFWithT = f2(a_cs$t_alpha[2]), csLoadFive = f2(a_cs$ctrl[3]), csLoadFiveT = f2(a_cs$t_ctrl[3]),
        simCsCorr = f2(cs_chk$corr), simCsRatio = f2(cs_chk$ratio), simOlsBeta = f2(sm[est == "OLS" & psi_pct == 0, beta]), simOlsBetaTh = f2(sm[est == "OLS" & psi_pct == 0, beta_theory]),
        simCorrOLS = f2(sm[est == "OLS" & psi_pct == 0, corr_true]), simAlphaOls = f2(sm[est == "OLS" & psi_pct > 0, alpha_pct]), simAlphaOlsTh = f2(sm[est == "OLS" & psi_pct > 0, alpha_theory_pct]),
        wealthMkt = formatC(tail(w$Market, 1), format = "f", digits = 0, big.mark = "\\,"), wealthBab = formatC(tail(w$`T-bills + BAB`, 1), format = "f", digits = 0), wealthRf = formatC(tail(w$`T-bills`, 1), format = "f", digits = 0),
        outlierMax = "300", rubbrN = "1")
stopifnot(!any(grepl("[0-9]", names(nm))))
writeLines(paste0("\\newcommand{\\n", names(nm), "}{", nm, "}"), "output/tables/numbers.tex")
cat("\nwrote", length(nm), "numbers; tables:", length(list.files("output/tables")), "figures:", length(list.files("output/figures")), "\n")


# ---- extras (added for the final slides): numbers that support the interpretation, all with NW 12 lags ----
# (1) factor loadings of BAB: which factors absorb the alpha (NMV: profitability and investment)
ld <- function(y, rhs, d = D) { z <- fit(y, rhs, d); data.table(term = c("alpha", rhs), est = z$est, t = z$t, n = z$n) }
load5 <- ld("y_base", mods$FF5); load4 <- ld("y_base", mods$`FF3+Mom`)
cat("\n== extras ==\nFF5 loadings of BAB:\n"); print(load5[, .(term, est = round(est, 3), t = round(t, 2))])
fwrite(rbind(cbind(model = "FF5", load5), cbind(model = "FF3+Mom", load4)), "output/extra_loadings.csv")

# (2) is BAB short coskewness? coskewness of BAB with the market (full sample) and a quadratic market term
xb <- dm$y_base - mean(dm$y_base); xm <- dm$mkt - mean(dm$mkt)
bab_cosk <- mean(xb * xm^2) / (sqrt(mean(xb^2)) * mean(xm^2))
D[, mkt2 := mkt^2]; quad <- fit("y_base", c("mkt", "mkt2"))
cat("coskewness of BAB:", round(bab_cosk, 3), "; quadratic term", round(quad$est["mkt2"], 2), "t", round(quad$t["mkt2"], 2), "\n")

# (3) why total coskewness is unrelated to beta: coskew_i = beta_i E[e_m^3] / (...) + residual part
#     residual coskewness = coskewness of the CAPM residual within the same 60-month window
rcs <- matrix(NA_real_, n, k)
for (t in 60:n) {
  x <- rv[(t - 59):t, , drop = FALSE]; ok <- colSums(is.na(x)) == 0; if (!any(ok)) next
  xc <- sweep(x[, ok, drop = FALSE], 2, colMeans(x[, ok, drop = FALSE])); mc <- mkt[(t - 59):t] - mean(mkt[(t - 59):t])
  e <- xc - outer(mc, colSums(xc * mc) / sum(mc^2))
  rcs[t, ok] <- colMeans(e * mc^2) / (sqrt(colMeans(e^2)) * mean(mc^2))
}
cr_res <- sapply(1:n, function(t) { ok <- !is.na(bv$fp[t, ]) & !is.na(rcs[t, ]); if (sum(ok) >= 9) cor(bv$fp[t, ok], rcs[t, ok]) else NA })
D[, crr := cr_res]; z_cr <- fit("crr", character(0)); D[, cbb := cb]; z_cb <- fit("cbb", character(0))
mskw <- sapply(1:n, function(t) if (t >= 60) skw(mkt[(t - 59):t]) else NA)
cat("corr(FP beta, coskew): mean", round(mean(cb, na.rm = TRUE), 3), "t", round(z_cb$t[1], 2),
    "; corr(FP beta, residual coskew): mean", round(mean(cr_res, na.rm = TRUE), 3), "t", round(z_cr$t[1], 2), "share > 0", round(mean(cr_res > 0, na.rm = TRUE), 2),
    "; corr over time with the market's 60m skewness", round(cor(cb, mskw, use = "complete.obs"), 2), "\n")
D[, rcsk := ret(lsr(rv, rcs))]; a_rcs <- alphas("y_base", "rcsk")
cat("BAB alphas with the residual-coskewness factor:\n"); print(a_rcs[, lapply(.SD, function(z) if (is.numeric(z)) round(z, 3) else z)])

# (4) costs: smallest c at which the net CAPM alpha is no longer significant at 5% (two-sided)
d0 <- D[!is.na(y_base) & !is.na(to_base)]
tnet <- function(cc) { y <- d0$y_base - cc / 1e4 * d0$to_base; m <- lm(y ~ d0$mkt); coeftest(m, vcov. = nw(m))[1, 3] }
c_sig <- uniroot(function(cc) tnet(cc) - 1.96, c(0, 48))$root
cat("cost at which the CAPM alpha loses 5% significance:", round(c_sig, 2), "bp; at 10 bp the cost is", round(10 * t3$to[1], 1), "bp per month\n")
cat("turnover on the market: slope", round(t3$b_to[1], 3), "x mean market", round(mean(d0$mkt), 4), "=", round(t3$b_to[1] * mean(d0$mkt), 4), "-> alpha(TO)", round(t3$a_to[1], 3), "vs mean", round(t3$mean_to[1], 3), "\n")

# (5) task 6: what does BAB add to a market investor? information ratio and the best Sharpe ratio of market + BAB
ir_of <- function(y, rhs) { m <- lm(reformulate(rhs, y), D[complete.cases(D[, c(y, rhs), with = FALSE])]); sqrt(12) * coef(m)[1] / sd(resid(m)) }
D[, y_net20 := y_base - 20 / 1e4 * to_base]
ir_c <- ir_of("y_base", "mkt"); ir_n <- ir_of("y_net20", "mkt"); ir_5 <- ir_of("y_base", mods$FF5)
sr_m <- sr(dm$mkt)
cat("IR vs CAPM", round(ir_c, 2), "-> best SR market + BAB", round(sqrt(sr_m^2 + ir_c^2), 2), "(market", round(sr_m, 2), "); net of 20 bp: IR", round(ir_n, 2),
    "-> SR", round(sqrt(sr_m^2 + ir_n^2), 2), "; IR vs FF5", round(ir_5, 2), "\n")

# (6) NMV: is the FP beta biased? market-cap-weighted average FP beta should be 1 (it is for OLS)
if (exists("NFIRM") && exists("FSIZE")) {
  mc <- as.matrix(NFIRM[, inds, with = FALSE]) * as.matrix(FSIZE[, inds, with = FALSE])
  wavg <- function(b) sapply(1:n, function(t) { ok <- !is.na(b[t, ]) & !is.na(mc[t, ]) & mc[t, ] > 0; if (sum(ok) >= 9) sum(mc[t, ok] * b[t, ok]) / sum(mc[t, ok]) else NA })
  D[, `:=`(avg_fp = wavg(bv$fp), avg_ols = wavg(bv$ols))]
  D[, vr := sapply(1:n, function(t) if (t >= 60) sd(mkt[(t - 11):t]) / sd(mkt[(t - 59):t]) else NA)]
  zb <- fit("avg_fp", "vr")
  cat("value-weighted average beta: FP mean", round(mean(D$avg_fp, na.rm = TRUE), 3), "sd", round(sd(D$avg_fp, na.rm = TRUE), 3),
      "range", paste(round(range(D$avg_fp, na.rm = TRUE), 2), collapse = "-"), "; OLS mean", round(mean(D$avg_ols, na.rm = TRUE), 3), "sd", round(sd(D$avg_ols, na.rm = TRUE), 3),
      "; FP avg on market vol ratio (12m/60m): slope", round(zb$est[2], 2), "t", round(zb$t[2], 1), "R2", round(zb$r2, 2), "\n")
  fwrite(D[!is.na(avg_fp), .(date, avg_fp, avg_ols, vr)], "output/extra_fp_bias.csv")
}
