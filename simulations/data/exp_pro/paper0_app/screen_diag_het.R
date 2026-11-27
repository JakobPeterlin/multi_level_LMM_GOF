args <- commandArgs(TRUE)
library(lme4)
ctl <- lmerControl(optimizer = "bobyqa")
br <- read.csv(args[1])
br$trial <- (br$Trial - 1) / 100; br$len <- br$OrthLength - 6
br$freq <- br$LogFrequency - mean(br$LogFrequency); br$fam <- br$LogFamilySize - mean(br$LogFamilySize)
br$rs <- (br$ReadingScore - mean(br$ReadingScore)) / 10
het <- function(m, d, g, lab) {
  d$res <- resid(m)
  re <- ranef(m)[[g]][, 1]; names(re) <- rownames(ranef(m)[[g]])
  sdg <- tapply(d$res, d[[g]], sd)
  cat(lab, ": residual SD by", g, ": min", round(min(sdg), 3), " median", round(median(sdg), 3), " max", round(max(sdg), 3),
      "; cor(SD, BLUP intercept) =", round(cor(sdg, re[names(sdg)]), 3),
      "; Fligner p =", signif(fligner.test(d$res, factor(d[[g]]))$p.value, 3), "\n")
}
m3p <- lmer(LogRT ~ trial + rs + len + freq + fam + PC1 + PC2 + PC3 + (1|Word) + (1 + trial + len + freq|Subject), br, REML = FALSE, control = ctl)
het(m3p, br, "Subject", "beginningReaders M4"); het(m3p, br, "Word", "beginningReaders M4")
lx <- read.csv(args[2]); lx$trial <- (lx$Trial - 1) / 100; lx$len <- lx$Length - mean(lx$Length); lx$freq <- lx$Frequency - mean(lx$Frequency)
l3 <- lmer(RT ~ trial + freq + NativeLanguage * len + (1|Word) + (1 + trial + len|Subject), lx, REML = FALSE, control = ctl)
het(l3, lx, "Subject", "lexdec L3"); het(l3, lx, "Word", "lexdec L3")
r <- resid(l3); cat("lexdec L3 resid skew", round(mean(r^3)/sd(r)^3, 3), " kurt", round(mean(r^4)/sd(r)^4, 3), "\n")
## lexdec with Baayen's full fixed part
l4 <- lmer(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1|Word) + (1 + trial + len|Subject), lx, REML = FALSE, control = ctl)
print(anova(l3, l4))
het(l4, lx, "Subject", "lexdec L4"); r <- resid(l4); cat("lexdec L4 resid skew", round(mean(r^3)/sd(r)^3, 3), " kurt", round(mean(r^4)/sd(r)^4, 3), "\n")
cat("lexdec Correct table:"); print(table(lx$Correct)); print(table(lx$PrevType))
