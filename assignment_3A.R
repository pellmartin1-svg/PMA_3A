# PMA Assignment 3C - Betting Against Beta on 49 Industry Portfolios
#
# Manal El Hariri, Ivan Ellecosta, Martin Pell
#-------------------------------------------------------------------------------

#-------------------------------------------------------------------------------
# 0. Settings ----

# Install and load packages
for (p in c("sandwich", "lmtest", "ggplot2", "frenchdata"))
  if (!requireNamespace(p, quietly = TRUE)) 
    install.packages(p, repos = "https://cloud.r-project.org")

suppressPackageStartupMessages(library(sandwich))
suppressPackageStartupMessages(library(lmtest))
suppressPackageStartupMessages(library(ggplot2))
suppressPackageStartupMessages(library(frenchdata))

# Find the folder for the working directory
script_dir <- tryCatch(dirname(rstudioapi::getSourceEditorContext()$path),
                       error = function(e) "")

if (!nzchar(script_dir)) {script_dir <- getwd()}

# Define the output folder
out_dir <- Sys.getenv("PMA_OUT_DIR", file.path(script_dir, "output"))
dir.create(out_dir, showWarnings = FALSE, recursive = TRUE)

# Set seed for reproducibility
set.seed(2026)

# Define some given parameters
end_ym <- 202609 
win <- 60     # estimation window in months
shrink <- 0.6 # Frazzini-Pedersen: weight on the time-series beta
min_n  <- 6   # minimum number of industries with a complete window

#-------------------------------------------------------------------------------
# 1. Read the Ken French Files ----

# Helper function to standradize every downloaded frenchdata table
clean_kf <- function(df) {
  df <- as.data.frame(df)
  names(df)[1] <- "ym"
  
  # Safety check for the dates
  if (inherits(df$ym, "Date")) df$ym <- as.integer(format(df$ym, "%Y%m"))
  
  # Replace -999 by NA
  df[df <= -99] <- NA
  df
}

# Download and parses every sub-table into a clean named list
ind_raw <- download_french_data("49 Industry Portfolios")
ind_value_weight <- clean_kf(ind_raw$subsets$data[[1]])
ind_equal_weight <- clean_kf(ind_raw$subsets$data[[2]])

ff3 <- as.data.frame(download_french_data("Fama/French 3 Factors")$subsets$data[[1]])
ff3 <- clean_kf(ff3)
mom <- as.data.frame(download_french_data("Momentum Factor (Mom)")$subsets$data[[1]])
mom <- clean_kf(mom)
ff5 <- as.data.frame(download_french_data("Fama/French 5 Factors (2x3)")$subsets$data[[1]])
ff5 <- clean_kf(ff5)

# Rename the tables
names(ff3)[2] <- "Mkt"
names(mom)[2] <- "Mom"
names(ff5) <- c("ym", "Mkt5", "SMB5", "HML5", "RMW", "CMA", "RF5")

# Sor the dates chronologically
ym <- sort(Reduce(intersect, list(ind_value_weight$ym, ind_equal_weight$ym,
                                  ff3$ym)))
ym <- ym[ym <= end_ym]

# Left-join FF3, Momentum, and FF5 onto one master date spine
FF <- Reduce(\(a, b) merge(a, b, by = "ym", all.x = TRUE),
             list(data.frame(ym = ym), ff3, mom, ff5))

# Sort the merged factor table chronologically
FF <- FF[order(FF$ym), ]

# Extract the market excess return and risk-free rate vectors
mkt <- FF$Mkt
rf <- FF$RF

# Calculate the excess return
R_vw <- as.matrix(ind_value_weight[match(ym, ind_value_weight$ym), -1]) - rf
R_ew <- as.matrix(ind_equal_weight[match(ym, ind_equal_weight$ym), -1]) - rf

# Store total number of months in the final aligned sample
T_all <- length(ym)

#-------------------------------------------------------------------------------
# 2. Task 1: Betas ----

# Define a function to compute rolling estimates
rolling_estimates <- function(R, mkt) {
  
  # Pre-allocate three empty T x N numeric matrices
  beta_ols <- beta_fp <- coskew <- matrix(NA_real_, nrow(R), ncol(R),
                                          dimnames = list(NULL, colnames(R)))
  
  # Loop over every month t
  for (t in win:nrow(R)) {
    
    # Define the 60-month estimation window
    window <- (t - win + 1):t
    
    # Slide the 60-month excess return for all industries
    X <- R[window, , drop = FALSE]
    m <- mkt[window]
    
    # Check what industries have zero missing values across all 60 months
    ok <- colSums(is.na(X)) == 0
    
    # If no industry has a complete 60-month window in month t
    if (!any(ok)) next
    
    # Keep only the industries with complete 60-month window
    X <- X[, ok, drop = FALSE]
    
    # Demean the 60 market returns and each industry's 60 returns column-wise
    m_dev <- m - mean(m)
    X_dev <- sweep(X, 2, colMeans(X))
    
    # Compute second sample moments
    var_m <- mean(m_dev^2)
    var_i <- colMeans(X_dev^2)
    cov_im <- colMeans(X_dev * m_dev)
    
    # (a) STANDARD 60-MONTHS OLS BETA
    beta_ols[t, ok] <- cov_im / var_m
    
    # 60-month return correlation with the market
    corr <- cov_im / sqrt(var_m * var_i)
    
    # Indices for the last 12 months of the 60-month window
    last12 <- 49:60
    
    # Compute 12-month sample standard deviationf for each industry and market
    sd_i <- apply(X[last12, , drop = FALSE], 2, sd)
    sd_m <- sd(m[last12])
    
    # (b) FRAZZININ-PEDERSEN SHRUNK BETA
    beta_fp[t, ok] <- shrink * corr * sd_i / sd_m + (1 - shrink)
  }
  # Return a named list containing 3 matrices
  list(ols = beta_ols, fp = beta_fp)
}

# Run the rolling estimation on both Value-Weighted (R_vw) and Equal-Weighted (R_ew)
est_vw <- rolling_estimates(R_vw, mkt)
est_ew <- rolling_estimates(R_ew, mkt)

#-------------------------------------------------------------------------------
# 3. Task 2: Betting Against Beta (BAB)----

# Define a helper function to compute long (wL) and short (wH) portfolio weights
port_weights <- function(x, scheme) {
  
  # Store the number of eligible industries in month t
  n <- length(x)
  
  # Define whether to use Frazzini-Pedersen rank weights
  if (scheme == "rank") {
    
    # Rank the signlas from 1 to n
    z <- rank(x)
    
    # Subtract the cross-sectional average rank
    d <- z - mean(z)
    
    # Compute normalizing constant, so both wL and wH sum to 1
    k <- 2 / sum(abs(d))
    
    # Return non-negative weights
    list(wL = k * pmax(-d, 0), wH = k * pmax(d, 0))
  } else {
    
    # Compute number of industries in the bottom up to third
    m <- floor(n / 3)
    
    # Get indices to sort x from lowest to highest
    o <- order(x)
    
    # Initialize empty weight vectors
    wL <- wH <- numeric(n)
    
    # Assign equal weights to lowest m industries and highest m industries
    wL[o[1:m]] <- 1 / m
    wH[o[(n - m + 1):n]] <- 1 / m
    
    # Return the equal-weighted weight vector
    list(wL = wL, wH = wH)
  }
}

# Define the main strategy engine: sort on "signal" at end of month t,
#   hedge = "lever" : BAB of Frazzini-Pedersen, r = rL / bL - rH / bH
#   hedge = "market": r = rL - rH + (bH - bL) * market
#   hedge = "none : r = rL - rH
run_strategy <- function(R, signal, scheme = "rank", hedge = "lever") {
  
  # Extract total number of months T and total number of industries N
  T <- nrow(signal)
  N <- ncol(signal)
  
  # Pre-allocate output vectors for strategy return, leg returns, leg betas
  ret <- rL <- rH <- bL <- bH <- mpos <- rep(NA_real_, T)
  
  # Pre.allocate a matrix to store signed portfolio positions
  pos <- matrix(NA_real_, T, N)
  
  # Loop over every portfolio formation month t from 1 to T-1
  for (t in 1:(T-1)) {
    # Extract sorting signal at end of month
    s <- signal[t, ]
    # Identify which industries have a non-missing signal
    ok <- !is.na(s)
    # Skip month t if fewer than min_n industries have valid signals
    if (sum(ok) < min_n) next
    
    # Compute long and short portfolio weights among valid industries
    w <- port_weights(s[ok], scheme)
    
    # Initialize full length-N weight vectors
    wL <- wH <- numeric(N)
    wL[ok] <- w$wL
    wH[ok] <- w$wH
    
    # Extract next month's excess returns
    r_next <- R[t + 1, ]
    r_next[is.na(r_next)] <- 0
    
    # Compute the unlevered excess returns of the long leg and short leg
    rL[t] <- sum(wL * r_next)
    rH[t] <- sum(wH * r_next)
    
    # Branch 1: Standard Frazzini-Pedersen leveraged BAB
    if (hedge == "lever") {
      # Compute ex-ante portfolio betas 
      bL[t] <- sum(wL[ok] * s[ok])
      bH[t] <- sum(wH[ok] * s[ok])
      
      # Skip the month if either leg beta is non-positive
      if (bL[t] <= 0 || bH[t] <= 0) next
      
      # Lever the low-beta leg and de-lever the high-beta, so both legs have beta = 1
      ret[t] <- rL[t] / bL[t] - rH[t] / bH[t]
      
      # Record the beta-scaled net industry weights
      pos[t, ] <- wL / bL[t] - wH / bH[t]
      mpos[t] <- 0
      
    # Branch 2: Dollar-neutral long-short hedged directly with the market index
    } else if (hedge == "market") {
      
      # Compute ex-ante portfolio betas of the long and short legas
      bL[t] <- sum(wL[ok] * s[ok])
      bH[t] <- sum(wH[ok] * s[ok])
      
      # Calculate the return
      ret[t] <- rL[t] - rH[t] + (bH[t] - bL[t]) * mkt[t + 1]
      
      # Record the unlevered industry weights and store the market hedge position
      pos[t, ] <- wL - wH
      mpos[t] <- bH[t] - bL[t]
      
    # Branch 3: Plain unhedged dollar-neutral long-short portolio
    } else {
      
      # Earn the raw spread rL - rH with no beta scaling or market hedge
      ret[t] <- rL[t] - rH[t]
      
      # Record the unlevered industry weights
      pos[t, ] <- wL - wH
      mpos[t] <- 0
    }
  }
  
  # Find the indices of all formation months t that produced a valid strategy
  keep <- which(!is.na(ret))
  
  # Build the output data frame
  out <- data.frame(ym = ym[keep + 1], ret = ret[keep],
                    rL = rL[keep], rH = rH[keep],
                    bL = bL[keep], bH = bH[keep])
  
  # Attach the position matrix and market hedge vector 
  attr(out, "pos") <- pos[keep, , drop = FALSE]
  attr(out, "mpos") <- mpos[keep]
  out
}

# Define a regression helper estimating OLS with Newey-West HAC standard errors
nw_reg <- function(y, ym_y, vars = NULL, extra = NULL) {
  
  # Start a data frame with the dependent variable y
  d <- data.frame(y = y)
  
  # If factor names are provided, merge the matching rows from the master FF table
  if (!is.null(vars)) d <- cbind(d, FF[match(ym_y, FF$ym), vars, drop = FALSE])
  
  # If extra regressors (e.g., CSK factor) are provided, append them as columns
  if (!is.null(extra)) d <- cbind(d, extra)
  
  # Keep only rows with no missing values across y and all regressors
  d <- d[complete.cases(d), , drop = FALSE]
  
  # Specify an intercept-only formula if no regressor exists, otherwise on all regressors
  form <- if (ncol(d) == 1) {y ~ 1} else {y ~ .}
  
  # Estimate the linear regression model by OLS
  fit <- lm(form, data = d)
  
  # Compute the automatic Newey-West lag truncation parameter
  lag <- floor(4 * (nrow(d) / 100)^(2 / 9))
  
  # Compute coefficient estimates and t-statistics 
  ct <- coeftest(fit, vcov. = NeweyWest(fit, lag = lag, prewhite = FALSE, adjust = FALSE))
  
  # Label the intercept as "alpha" and keep the factor names on the slopes
  nm <- c("alpha", rownames(ct)[-1])
  
  # Return a list of named coefficients
  list(coef = setNames(ct[, 1], nm), t = setNames(ct[ ,3], nm), n = nrow(d))
}

# Define the three benchmark factor models: CAPM, 4-factor and FF-5factor
models <- list("CAPM" = "Mkt", "FF3 + Mom" = c("Mkt", "SMB", "HML", "Mom"),
               "FF5" = c("Mkt5", "SMB5", "HML5", "RMW", "CMA"))

# Define a helper function to run all three factor models on a return series
alpha_table <- function(y, ym_y, extra = NULL) {
  
  # Loop over each model, name
  do.call(rbind, lapply(names(models), function(m) {
    
    # Run the Newey-West regression for model m
    f <- nw_reg(y, ym_y, models[[m]], extra)
    
    # Identify the market factor column name
    mk <- if (m == "FF5") {"Mkt5"} else {"Mkt"}
    
    # Build a one-row data frame
    out <- data.frame(model = m, alpha = f$coef[["alpha"]], t_alpha = f$t[["alpha"]],
                      mkt_beta = f$coef[[mk]], t_mkt_beta = f$t[[mk]],
                      n = f$n)
    
    # If an extra regresor was included, also record its factor loading
    if (!is.null(extra)) {
      out$csk_loading <- f$coef[["CSK"]]
      out$t_csk <- f$t[["CSK"]]
    }
    out
  }))
}

# Helper function for annualized Sharpe Ratio
sharpe <- function(x) mean(x) / sd(x) * sqrt(12)

# Helper function for sample skeweness
skewness <- function(x) {
  d <- x - mean(x)
  mean(d^3) / mean(d^2)^(1.5)
}

# BAB WITH VALUE-WEIGHTED INDUSTRIES

# Run the baseline BAB strategy on value-weighted excess returns
bab <- run_strategy(R_vw, est_vw$fp, scheme = "rank", hedge = "lever")

# Extract the market excess returns aligned to the exact months in which we have BAB returns
mkt_b <- FF$Mkt[match(bab$ym, FF$ym)]

# Extract the risk-free rate aligned to the exact months
rf_b <- FF$RF[match(bab$ym, FF$ym)]

# (1) Average excess return, standard deviation and SR: BAB vs Market
bab_vs_market <- data.frame(series = c("BAB", "Market"),
                            mean_pct_month = round(c(mean(bab$ret), mean(mkt_b)),4),
                            t_mean = round(c(nw_reg(bab$ret, bab$ym)$t[1], 
                                       nw_reg(mkt_b, bab$ym)$t[1]), 4),
                            mean_pct_year = round(12 * c(mean(bab$ret), mean(mkt_b)),4),
                            sd_pct_year = round(sqrt(12) * c(sd(bab$ret), sd(mkt_b)),4),
                            sharpe = round(c(sharpe(bab$ret), sharpe(mkt_b)),4))

print(bab_vs_market, digits = 4, row.names = FALSE)

write.csv(bab_vs_market, file.path(out_dir, "task2_bab_vs_market.csv"), 
          row.names = FALSE)

# (2) Cumulative wealth
wealth <- data.frame(date = rep(bab$ym %/% 100 + ((bab$ym %% 100) - 0.5) / 12, 3),
                     wealth = c(cumprod(1 + (rf_b + bab$ret) / 100),
                                cumprod(1 + (rf_b + mkt_b) / 100),
                                cumprod(1 + rf_b / 100)),
                     series = rep(c("T-bills + BAB", "Market", "T-bills"),
                                  each = nrow(bab)))
p_wealth <- ggplot(wealth, aes(date, wealth, colour = series)) + 
  geom_line(linewidth = 1) + scale_y_log10() + 
  scale_colour_manual(values = c("T-bills + BAB" = "#0B2545", "Market" = "#C0392B",
                                 "T-bills" = "grey40")) +
  labs(x = NULL, y = "Wealth of USD 1 (log scale)", colour = NULL,
       title = "Cumulative Wealth") + theme_minimal(base_size = 14)

ggsave(file.path(out_dir, "task2_cumulative_wealth.png"), p_wealth, width = 10,
       height = 5.6, dpi = 150)

# (3) Ex-post beta of BAB and test of H0: beta = 0
capm <- nw_reg(bab$ret, bab$ym, "Mkt")

# Store the ex-post CAPM beta
beta_test <- data.frame(ex_post_beta = capm$coef[["Mkt"]], 
                        t_stat = round(capm$t[["Mkt"]], 4),
                        p_value = round(2 * pnorm(-abs(capm$t[["Mkt"]])), 4))
print(beta_test, digits = 4 )

write.csv(beta_test, file.path(out_dir, "task2_beta_test.csv"), row.names = FALSE)

# (4) Alphas relative to CAPM, FF3 + Mom, FF5
alphas <- alpha_table(bab$ret, bab$ym)

print(alphas, digits = 4)

write.csv(alphas, file.path(out_dir, "task2_alphas.csv"), row.names = FALSE)

#-------------------------------------------------------------------------------
# 4. Task 3: Construction Choices ----

# Build a named list of strategy variants, changing one construction choice at a time
variants <- list(
  # Baseline BAB from Task 2
  "Baseline" = bab,
  
  # Use equal-weighted Industry returns and betas est. from equal-weighted returns
  "(a) Equal-Weighted Industry" = run_strategy(R_ew, est_ew$fp, "rank", "lever"),
  
  # Assign equal-weights to the bottom third and top third instead of rank weights
  "(b) Equal Weights - Thirds" = run_strategy(R_vw, est_vw$fp, "third", "lever"),
  
  # Form a dollar-neutral L - H portfolio and hedge market exposure
  "(c) Hedge with Market" = run_strategy(R_vw, est_vw$fp, "rank", "market"),
  
  # Sort and scale legs using 60-month OLS betas instead
  "(d) OLS Betas" = run_strategy(R_vw, est_vw$ols, "rank", "lever"))

# Define a helper function to compute summary metrics for a single strategy
variant_row <- function(d, label) {
  
  # Run CAPM, FF3+Mom, FF5 regressons on the variant's monthly excess retuns
  a <- alpha_table(d$ret, d$ym)
  
  # Combine performance, beta, and multi-factor alphas
  data.frame(variant = label,
             mean_pct_month = mean(d$ret),
             sd_pct_month = sqrt(12) * sd(d$ret),
             sharpe = sharpe(d$ret),
             ex_post_beta = a$mkt_beta[1],
             t_beta = a$t_mkt_beta[1],
             capm_alpha = a$alpha[1],
             t_capm = a$t_alpha[1],
             ff3mom_alpha = a$alpha[2],
             t_ff3mom = a$t_alpha[2],
             ff5_alpha = a$alpha[3],
             t_ff5 = a$t_alpha[3])
}

# Apply the function across all variants and stack the results into one table
task3_variants <- do.call(rbind, Map(variant_row, variants, names(variants)))

print(task3_variants, digits = 4, row.names = FALSE)
write.csv(task3_variants, file.path(out_dir, "task3_variants.csv"), row.names = FALSE)

# Turnover and Break-Even transaction cost of the baseline BAB

# Extract the T x 49 matrix of beta-scaled industry positions stored on baseline
pos <- attr(bab, "pos")

# Compute monthy turnover following formula on assignment
turnover <- c(NA, rowSums(abs(diff(pos))))

# Identify the months where turnover is available
use <- !is.na(turnover)

# Estimate the gross CAPM alpha of baseline BAB over months where turnover is available
alpha_bab <- coef(lm(bab$ret[use] ~ mkt_b[use]))[[1]]

# Estimate the CAPM intercept of the monthly turnover series
alpha_turnover <- coef(lm(turnover[use] ~ mkt_b[use]))[[1]]

# Create summary table
turnover_cost <- data.frame(avg_monthly_turnover = mean(turnover, na.rm = TRUE),
                            capm_alpha_bab = alpha_bab,
                            alpha_of_turnover = alpha_turnover,
                            break_even_cost_bp = 100 * alpha_bab / alpha_turnover,
                            approx_cost_bp = 100 * alpha_bab / mean(turnover, na.rm = TRUE))
print(turnover_cost, digits = 4, row.names = FALSE)
write.csv(turnover_cost, file.path(out_dir, "task3_turnover_cost.csv"), row.names = FALSE)

#-------------------------------------------------------------------------------
# 5. Task 4: Skewness ----

# Define a function to compute rolling 60-month coskeweness for each country
rolling_coskew <- function(R, mkt) {
  
  # Pre.allocate an empty T x T numeric matirx
  coskew <- matrix(NA_real_, nrow(R), ncol(R), dimnames = list(NULL, colnames(R)))
  
  # Loop over every month t starting at win
  for (t in win:nrow(R)) {
    
    # Define the 60-month estimation window ending at month t
    window <- (t - win + 1):t
    
    # Extract the 60-month industry excess return
    X <- R[window, , drop = FALSE]
    m <- mkt[window]
    
    # Identify industries with a complete 60-month window
    ok <- colSums(is.na(X)) == 0
    
    # Skip month t if no industry has a complete 60-month window
    if (!any(ok)) next
    
    # Subset the return matrix
    X <- X[, ok, drop = FALSE]
    
    # Demean the 60 market returns and demean each industry's 60 returns
    m_dev <- m - mean(m)
    X_dev <- sweep(X, 2, colMeans(X))
    
    # Compute the sampel coskewness
    coskew[t, ok] <- colMeans(X_dev * m_dev^2) / 
      sqrt(colMeans(X_dev^2) * mean(m_dev^2))
  }
  
  # Return the matrix with the estimates
  coskew
}

# Compute the rolling skewness on the value-weighted industry excess returns
coskew <- rolling_coskew(R_vw, mkt)

# (a) Average Cross-Sectional Correlation between beta and coskewness

# Define a helper function to compute the time-series average
avg_corr <- function(beta) {
  
  # Loop over all months and compute Pearson correlation
  r <- sapply(1:T_all, function(t) {
    
    # Require both beta and coskweness to be non-missing
    ok <- !is.na(beta[t, ]) & !is.na(coskew[t, ])
    
    # Require at least 10 valid industries
    if (sum(ok) < 10) {NA} else {cor(beta[t, ok], coskew[t, ok])}
  })
  
  # Average the monthly cross-sectional correlations
  mean(r, na.rm = TRUE)
}

# Build a summary table
corr_beta_coskew <- data.frame(
  beta = c("FP beta", "OLS beta"),
  avg_cross_sectional_corr = c(avg_corr(est_vw$fp), avg_corr(est_vw$ols)))

print(corr_beta_coskew, digits = 6, row.names = FALSE)

write.csv(corr_beta_coskew, file.path(out_dir, "task4_corr_beta_coskew.csv"), row.names = FALSE)

# (2) Coskewness factor: long the lowest, short the highest coskewnes

# Run the strategy function on rolling coskewness with rank weights and no hedge
csk <- run_strategy(R_vw, coskew, scheme = "rank", hedge = "none")
stopifnot(identical(csk$ym, bab$ym))

# (3) Skewness of the BAB returns (compared to Market and Coskewness Factor)
skew_bab <- data.frame(
  series = c("BAB", "Market", "Coskewness factor"),
  skewness = c(skewness(bab$ret), skewness(mkt_b), skewness(csk$ret))
)

print(skew_bab, digits = 4, row.names = FALSE)
write.csv(skew_bab, file.path(out_dir, "task4_skewness.csv"), row.names = FALSE)

# (4) Alphas of BAB without and with the coskewness factor in the factor models

# Stack the multi-factor alpha tables
alphas_csk <- rbind(
  cbind(specification = "without CSK", alpha_table(bab$ret, bab$ym), 
        csk_loading = NA, t_csk = NA),
  cbind(specification = "with CSK", alpha_table(bab$ret, bab$ym, 
                                                extra = data.frame(CSK = csk$ret)))
)

print(alphas_csk, digits = 4, row.names = FALSE)

write.csv(alphas_csk, file.path(out_dir, "task4_alphas_with_csk.csv"), row.names = FALSE)

#-------------------------------------------------------------------------------
# 6. Tasks 5 and 6: Interpretation and Advice ----
