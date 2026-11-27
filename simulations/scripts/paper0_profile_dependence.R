# From paper0: Rscript simulations/scripts/paper0_profile_dependence.R
# Paired Gaussian calibration at one nonzero threshold of the three-point profile.
set.seed(20261119)
subjects <- 20L
items <- 20L
cells <- subjects * items
residual_rank <- 3L * cells - subjects - items
runs <- 10000L
draws <- 999L
alpha <- 0.05
cutoff <- floor(alpha * (draws + 1L))
omitted_sd <- c(0, 1)
rejections <- matrix(0L, nrow = 2L, ncol = 2L,
                     dimnames = list(NULL, c("fresh", "cell")))
for (replicate in seq_len(runs)) {
  # In an orthonormal profile basis the quadratic contrast is q.
  # The independent intercept and linear contrasts contribute this residual SS.
  q <- rnorm(cells)
  omitted <- rnorm(cells)
  other_ss <- rchisq(1L, residual_rank - cells)
  index <- draws + 1L - cutoff
  critical <- sort(abs(rnorm(draws)), partial = index)[index]
  for (j in seq_along(omitted_sd)) {
    quadratic <- q + sqrt(3) * omitted_sd[j] * omitted
    observed <- abs(sum(quadratic)) / sqrt(cells)
    fresh_sd <- sqrt((other_ss + sum(quadratic^2)) / residual_rank)
    cell_sd <- sqrt(mean(quadratic^2))
    # A Gaussian multiplier on a whole cell gives this conditional normal SD.
    rejections[j, ] <- rejections[j, ] + (observed > critical * c(fresh_sd, cell_sd))
  }
}
result <- data.frame(omitted_variance = omitted_sd^2, runs = runs, draws = draws,
                     fresh_rejections = rejections[, "fresh"],
                     cell_rejections = rejections[, "cell"])
write.csv(result, "simulations/results/profile_dependence.csv", row.names = FALSE)
print(result, row.names = FALSE)
