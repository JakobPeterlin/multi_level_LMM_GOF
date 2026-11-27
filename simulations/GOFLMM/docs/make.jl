using GOFLMM
using Documenter

DocMeta.setdocmeta!(GOFLMM, :DocTestSetup, :(using GOFLMM); recursive = true)

makedocs(;
    modules = [GOFLMM],
    authors = "JakobPeterlin",
    repo = "https://github.com/JakobPeterlin/GOFLMM.jl/blob/{commit}{path}#{line}",
    sitename = "GOFLMM.jl",
    format = Documenter.HTML(;
        prettyurls = get(ENV, "CI", "false") == "true",
        canonical = "https://JakobPeterlin.github.io/GOFLMM.jl",
        assets = String[],
    ),
    pages = ["Home" => "index.md"],
)

deploydocs(; repo = "github.com/JakobPeterlin/GOFLMM.jl")
