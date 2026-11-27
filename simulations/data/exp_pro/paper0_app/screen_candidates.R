## Screening of candidate data sets (dimensions, response, factors). Paths passed as arguments.
args <- commandArgs(TRUE)
lr <- args[1]; fw <- args[2]; mr <- args[3]
ld <- function(f, lower = FALSE) { e <- new.env(); load(f, envir = e); d <- get(ls(e)[1], envir = e); if (lower) names(d) <- tolower(names(d)); d }
desc <- function(name, d, resp, factors, covs) {
  cat("\n==========", name, ": n =", nrow(d), " cols:", paste(names(d), collapse = ","), "\n")
  y <- d[[resp]]
  cat(" response", resp, ": distinct", length(unique(y)), " summary", format(summary(y), digits = 4), "\n")
  q <- quantile(y, c(0, .01, .5, .99, 1), na.rm = TRUE); cat(" quantiles", format(q, digits = 4), "\n")
  tb <- sort(table(y), decreasing = TRUE)[1:3]; cat(" most frequent values", names(tb), "counts", tb, " share top", round(tb[1] / length(y), 4), "\n")
  m <- mean(y, na.rm = TRUE); s <- sd(y, na.rm = TRUE)
  cat(" skewness", round(mean((y - m)^3, na.rm = TRUE) / s^3, 3), " kurtosis", round(mean((y - m)^4, na.rm = TRUE) / s^4, 3), "\n")
  for (f in factors) {
    g <- table(d[[f]]); cat(" factor", f, ": groups", length(g), " size min/med/max", min(g), median(g), max(g), " groups of size 1:", sum(g == 1), "\n")
    for (v in covs) {
      nv <- tapply(d[[v]], d[[f]], function(x) length(unique(x)))
      cat("   within", f, "distinct values of", v, ": median", median(nv), " share of groups with >=2:", round(mean(nv >= 2), 3), "\n")
    }
  }
}
br <- ld(file.path(lr, "beginningReaders.rda"))
desc("beginningReaders", br, "LogRT", c("Subject", "Word"), c("Trial", "LogFrequency", "OrthLength", "ReadingScore"))
lx <- ld(file.path(lr, "lexdec.rda"))
desc("lexdec", lx, "RT", c("Subject", "Word"), c("Trial", "Frequency", "NativeLanguage"))
dn <- ld(file.path(lr, "danish.rda"))
desc("danish", dn, "LogRT", c("Subject", "Word"), c("Rank", "LogWordFreq"))
ph <- ld(file.path(lr, "primingHeidPrevRT.rda"))
desc("primingHeidPrevRT", ph, "RT", c("Subject", "Word"), c("Trial"))
sp <- ld(file.path(lr, "selfPacedReadingHeid.rda"))
desc("selfPacedReadingHeid", sp, "RT", c("Subject", "Word"), c("Frequency"))
jsp <- ld(file.path(fw, "jsp.rda"))
desc("jsp (math)", jsp, "math", c("school", "class", "id"), c("year", "raven"))
desc("jsp (english)", jsp, "english", c("school", "class", "id"), c("year", "raven"))
st <- ld(file.path(mr, "star.rda"), TRUE)
desc("star (math)", st[!is.na(st$math), ], "math", c("id", "tch", "sch"), c("gr", "exp", "read"))
desc("star (read)", st[!is.na(st$read), ], "read", c("id", "tch", "sch"), c("gr", "exp"))
ch <- ld(file.path(mr, "Chem97.rda"), TRUE)
desc("Chem97 (score)", ch, "score", c("lea", "school"), c("gcsescore", "age"))
desc("Chem97 (gcsescore)", ch, "gcsescore", c("lea", "school"), c("age"))
ss <- ld(file.path(mr, "ScotsSec.rda"), TRUE)
desc("ScotsSec", ss, "attain", c("primary", "second"), c("verbal"))
ex <- ld(file.path(mr, "Exam.rda"), TRUE)
desc("Exam", ex, "normexam", c("school"), c("standlrt"))
library(nlme)
desc("Wafer", as.data.frame(Wafer), "current", c("Wafer", "Site"), c("voltage"))
sw <- as.data.frame(Spruce); desc("Spruce", sw, "logSize", c("plot", "Tree"), c("days"))
desc("Pixel", as.data.frame(Pixel), "pixel", c("Dog", "Side"), c("day"))
desc("Oats", as.data.frame(Oats), "yield", c("Block", "Variety"), c("nitro"))
