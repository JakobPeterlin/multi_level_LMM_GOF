.PHONY: all check lean figures fixed-reference profile-dependence
all:
	mkdir -p build
	python3 scripts/build.py
	python3 scripts/check_build.py
check:
	python3 scripts/check_build.py
lean:
	cd lean && lake build
	python3 lean/check.py
# Rebuild every generated display from the stored CSV files (no simulation, no model fit):
# tables/sim-*.tex, figures/sim-*.pdf (simulations) and tables/app-lexdec*.tex,
# figures/app-lexdec-paths.pdf (application).
figures:
	Rscript simulations/scripts/paper0_projection_figure.R
	cd simulations && julia +1.12 --project=. scripts/paper0_displays.jl
	Rscript simulations/scripts/paper0_ordering_power.R
	cd simulations && julia +1.12 --project=. scripts/paper0_nongauss_table.jl
	cd simulations && julia +1.12 --project=. scripts/paper0_app_displays.jl

fixed-reference:
	Rscript simulations/scripts/paper0_fixed_reference.R

profile-dependence:
	Rscript simulations/scripts/paper0_profile_dependence.R
