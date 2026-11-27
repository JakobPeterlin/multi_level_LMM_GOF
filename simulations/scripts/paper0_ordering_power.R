# Run from paper0. All values are stored Monte Carlo rejection rates.
main <- read.csv("simulations/results/figure_values.csv")
power <- subset(main, figure == "sim-power" & n == 4000)
benchmark <- read.csv("simulations/data/exp_pro/paper0_oempty/rates_O0_bench.csv")
fixed_order <- subset(benchmark, fit == "ML" & n == 4000 & hypothesis == "slope1" &
                        process == "O0" & statistic == "CvM" & weights == "minp")
estimates <- rbind(power[c("panel", "series", "rate")],
                   data.frame(panel = paste0(fixed_order$design, "/slope1"),
                              series = "O0", rate = fixed_order$rate))
orderings <- c("O0", "O_1", "O")
designs <- c("nested", "crossed")
colours <- c("#275a76", "#ae552a", "#777777")
pdf("figures/ordering-power.pdf", width = 6.9, height = 2.65, useDingbats = FALSE)
par(mfrow = c(1, 2), mar = c(2.15, 3.05, 1.45, 0.45), oma = c(1.3, 0, 0, 0),
    mgp = c(1.9, 0.4, 0), tcl = -0.22, family = "Helvetica", las = 1)
for (alternative in c("fixed", "slope1")) {
  heights <- sapply(designs, function(d) vapply(orderings, function(o) {
    hit <- subset(estimates, panel == paste(d, alternative, sep = "/") & series == o)
    stopifnot(nrow(hit) == 1L)
    100 * hit$rate
  }, numeric(1)))
  pos <- barplot(heights, beside = TRUE, col = colours, border = NA, axes = FALSE,
                 ylim = c(0, 100), names.arg = c("Nested", "Crossed"),
                 cex.names = 0.86, ylab = "Rejections (%)")
  axis(2, at = seq(0, 100, 25), cex.axis = 0.75)
  abline(h = 5, col = "#333333", lty = 3)
  text(pos, heights + 5, labels = round(heights), cex = 0.76)
  title(if (alternative == "fixed") "Omitted quadratic mean" else "Omitted subject slope",
        adj = 0, cex.main = 0.94)
}
par(fig = c(0, 1, 0, 1), mar = rep(0, 4), oma = rep(0, 4), new = TRUE)
plot.new()
legend("bottom", horiz = TRUE, bty = "n", fill = colours, border = NA,
       legend = c("Fixed prediction", "With subject effect", "Full prediction"),
       cex = 0.80, x.intersp = 0.45)
invisible(dev.off())
