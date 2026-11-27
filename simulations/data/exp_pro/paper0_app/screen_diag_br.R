args <- commandArgs(TRUE)
br <- read.csv(args[1])
br$trial <- (br$Trial - 1) / 100; br$len <- br$OrthLength - 6
br$freq <- br$LogFrequency - mean(br$LogFrequency); br$fam <- br$LogFamilySize - mean(br$LogFamilySize)
br$rs <- (br$ReadingScore - mean(br$ReadingScore)) / 10
library(lme4)
ctl <- lmerControl(optimizer = "bobyqa")
m3 <- lmer(LogRT ~ trial + rs + len + freq + fam + (1|Word) + (1 + trial + len + freq|Subject), br, REML = FALSE, control = ctl)
br$res <- resid(m3)
o <- order(br$Subject, br$Trial); b <- br[o, ]
lag1 <- function(d) { r <- d$res; if (length(r) < 3) return(NA); cor(r[-1], r[-length(r)]) }
ac <- sapply(split(b, b$Subject), lag1)
cat("within-subject lag-1 autocorrelation of conditional residuals (by trial order): mean", round(mean(ac), 3), " median", round(median(ac), 3), " share > 0:", mean(ac > 0), "\n")
## gap in trials between consecutive retained trials
gaps <- unlist(lapply(split(b$Trial, b$Subject), diff)); print(summary(gaps))
## residual distribution
r <- br$res; cat("resid quantiles", round(quantile(r, c(0, .001, .01, .05, .5, .95, .99, .999, 1)), 3), "\n")
cat("LogRT < log(300):", sum(br$LogRT < log(300)), " < log(400):", sum(br$LogRT < log(400)), " > log(3000):", sum(br$LogRT > log(3000)), "\n")
## by-word random slope for rs?
m3w <- update(m3, . ~ . - (1|Word) + (1 + rs|Word))
print(anova(m3, m3w))
## previous RT covariates
m3p <- update(m3, . ~ . + PC1 + PC2 + PC3)
print(anova(m3, m3p)); br$res2 <- resid(m3p); b <- br[o, ]
ac2 <- sapply(split(b, b$Subject), function(d) { r <- d$res2; cor(r[-1], r[-length(r)]) })
cat("autocorrelation after PCs: mean", round(mean(ac2), 3), "\n")
## quadratic trial and length
m3q <- update(m3, . ~ . + I(trial^2) + I(len^2))
print(anova(m3, m3q)); print(summary(m3q)$coefficients)
