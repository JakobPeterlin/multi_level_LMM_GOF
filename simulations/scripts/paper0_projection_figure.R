# From paper0: Rscript simulations/scripts/paper0_projection_figure.R
set.seed(2023)
x <- seq(-1, 1, length.out = 21)
group <- factor(rep(1:3, each = length(x)))
xx <- rep(x, 3)
n <- length(xx)
offset <- c(-0.8, 0, 0.8)[group]
curvature <- 1.4 * xx^2
design <- qr(model.matrix(~ group + xx))
shifts <- cbind(offset, offset + curvature)
projected_shifts <- qr.resid(design, shifts)
stopifnot(max(abs(projected_shifts[, 1])) < 1e-12,
          max(abs(projected_shifts[, 2] - (curvature - mean(curvature)))) < 1e-12)

# The figure shows panels A and B (the former C and D); the projected shifts
# above only check the projection. Both data sets use the same noise. Balance
# makes the mixed-model fixed
# prediction the pooled fitted line. Its positive slope orders by x in both.
linear_y <- xx + offset + rnorm(n, sd = 0.5)
responses <- cbind(linear_y, linear_y + curvature)
pooled_design <- qr(cbind(1, xx))
stopifnot(all(qr.coef(pooled_design, responses)[2, ] > 0))
weights <- outer(x, xx, ">=")
residuals <- qr.resid(design, responses)
residual_scale <- sqrt(colSums(residuals^2) / (n - design$rank))
primary <- weights %*% sweep(residuals, 2, residual_scale, "/") / sqrt(n)

draws <- 999L
signs <- matrix(sample(c(-1, 1), n * draws, replace = TRUE), nrow = n)
secondary <- weights %*% qr.resid(design, signs) / sqrt(n)
# Each distinct x occurs three times, so the grid gets equal weights.
root_cvm <- function(paths) sqrt(colMeans(paths^2))
secondary_stats <- root_cvm(secondary)
p_values <- vapply(root_cvm(primary), function(statistic) {
  (1 + sum(secondary_stats >= statistic)) / (draws + 1)
}, numeric(1))

primary_colour <- "#174D64"
reference_colour <- "grey73"
shown <- seq_len(19)
path_limit <- ceiling(2 * max(abs(c(primary, secondary[, shown])))) / 2
pdf("figures/intro-projection.pdf", width = 7.25, height = 2.55,
    family = "Helvetica", useDingbats = FALSE)
par(mfrow = c(1, 2), mar = c(2.45, 3.75, 1.75, 0.75), oma = c(1.35, 0, 0, 0),
    mgp = c(2.65, 0.50, 0), tcl = -0.22, cex = 0.94, las = 1)

panel <- function(title_text, ylab, ylim, ticks, xlab) {
  plot(range(x), ylim, type = "n", xlab = "", ylab = ylab,
       axes = FALSE, xaxs = "i", yaxs = "i")
  axis(1, at = c(-1, 0, 1))
  mtext(xlab, side = 1, line = 1.48)
  axis(2, at = ticks, labels = format(ticks, trim = TRUE))
  box(bty = "l", col = "grey55")
  abline(h = 0, col = "grey68", lty = 3)
  title(title_text, adj = 0, cex.main = 0.99)
}

titles <- c("A   Linear mean", "B   Omitted curvature")
for (j in 1:2) {
  panel(titles[j], "Cumulative process", c(-path_limit, path_limit),
        c(-1, 0, 1), "Ordering threshold (x)")
  matlines(x, secondary[, shown], type = "s", col = reference_colour, lty = 1, lwd = 0.8)
  lines(x, primary[, j], type = "s", col = primary_colour, lwd = 2.6)
  legend("topright", sprintf("p = %.3f", p_values[j]), bty = "n", inset = c(0.008, -0.02),
         text.col = primary_colour, cex = 0.91)
}
par(fig = c(0, 1, 0, 1), oma = rep(0, 4), mar = rep(0, 4), new = TRUE)
plot.new()
legend("bottom", c("Primary path", "Secondary paths"), col = c(primary_colour, reference_colour),
       lty = 1, lwd = c(2.6, 1.2), horiz = TRUE, bty = "n", cex = 0.93, y.intersp = 0.7)
invisible(dev.off())
