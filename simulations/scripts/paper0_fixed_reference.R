# From paper0: Rscript simulations/scripts/paper0_fixed_reference.R
# Independent response errors. Balanced covariate profiles permit exact fast
# evaluation of the fitted statistic and every reference without matrix refits.
set.seed(19112026)
B <- 199L
runs <- 2000L
x <- -2:2
schools <- 40L
cells <- schools * 3L
n <- length(x) * cells
unit <- rep(seq_len(schools), each = 3L)
item <- rep(seq_len(3L), schools)
X <- cbind(1, x)
score_weights <- function(direction) {
  eta <- direction * x
  # With five equiprobable profiles the empirical central 90% range is four.
  u <- 2 * outer(eta, eta, "-") / diff(range(eta))
  u[] <- pmax(0, pmin(1, u))
  qr.resid(qr(X), 1 - 10*u^3 + 15*u^4 - 6*u^5)
}
weights <- lapply(c(1, -1), score_weights)
mammen_p <- (sqrt(5) - 1)/(2*sqrt(5))
draw_sums <- function(law) {
  draws <- switch(law, Gaussian = rnorm(5*B, sd = sqrt(cells)),
    Rademacher = 2*rbinom(5*B, cells, 0.5) - cells,
    Mammen = cells*(1-sqrt(5))/2 + sqrt(5)*rbinom(5*B, cells, mammen_p))
  matrix(draws, B, 5)
}
methods <- c("Gaussian", "Rademacher", "Mammen", "Unit signs", "Unit normal")
run_cell <- function(layout, curvature) {
  rejected <- numeric(length(methods))
  for (replicate in seq_len(runs)) {
    e <- matrix(rexp(n) - 1, nrow = 5) + curvature * x^2
    # Adding any fitted random intercept changes only terms removed here.
    slope_error <- sum(x * e)/(cells * sum(x^2))
    C <- weights[[if (1 + slope_error > 0) 1L else 2L]]
    means <- colMeans(e)
    fitted <- if (layout == "Nested") means else
      ave(means, unit) + ave(means, item) - mean(means)
    residual <- sweep(e, 2, fitted, "-") - slope_error * x
    rank_R <- if (layout == "Nested") n-cells-1L else n-schools-length(unique(item))
    scale <- sqrt(sum(residual^2)/rank_R)
    unit_pieces <- rowsum(t(residual) %*% C, unit) / scale
    primary <- mean(colSums(unit_pieces)^2)
    refs <- lapply(methods[1:3], function(law) draw_sums(law) %*% C)
    refs[[4]] <- matrix(sample(c(-1,1), B*schools, TRUE), B) %*% unit_pieces
    refs[[5]] <- matrix(rnorm(B*schools), B) %*% unit_pieces
    # All paths omit the same factor 1/sqrt(n); all squared statistics omit 1/n.
    p <- vapply(refs, function(w) (1+sum(rowMeans(w^2) >= primary))/(B+1), 0.0)
    rejected <- rejected + (p <= 0.05)
  }
  data.frame(layout, curvature, method=methods, n, units=schools, runs, draws=B,
             rejections=rejected, rate=rejected/runs)
}
result <- do.call(rbind, lapply(c("Nested","Crossed"), function(layout)
  do.call(rbind, lapply(c(0,0.04), function(curvature) run_cell(layout,curvature)))))
write.csv(result, "simulations/results/fixed_reference.csv", row.names = FALSE)
print(result, row.names = FALSE)

# Keep the manuscript table tied to the integer counts above.
table_rows <- character()
for (gamma in c(0, 0.04)) {
  for (layout in c("Nested", "Crossed")) {
    cell <- result[result$layout == layout & result$curvature == gamma, ]
    stopifnot(identical(cell$method, methods))
    fields <- c(layout, format(gamma), sprintf("%.2f", 100 * cell$rate))
    table_rows <- c(table_rows, paste0(paste(fields, collapse = " & "), " \\\\"))
  }
}
table_header <- c("\\begin{tabular}{@{}llrrrrr@{}}",
  "\\toprule",
  " & &\\multicolumn{3}{c}{Fresh draws}&\\multicolumn{2}{c}{Unit multipliers}\\\\",
  "\\cmidrule(lr){3-5}\\cmidrule(l){6-7}",
  "Design & Curvature & Gaussian & Signs & Mammen & Signs & Gaussian\\\\",
  "\\midrule")
table_footer <- c("\\bottomrule",
  "\\end{tabular}")
writeLines(c(table_header, table_rows, table_footer), "tables/fixed-reference-rows.tex")
