# Reproduction notes — Two-term Hausdorff stability

This supplement accompanies the working paper `07_final/reuleaux.pdf`. All paths below start at the directory containing `07_final/` and `supplement/`. The supplied plots and checks require no network or external datasets. They are not used to prove the asymptotic statements.

## Running the checks

Tested with CPython 3.10.8 (64-bit Windows), NumPy 2.2.6, SciPy 1.15.3 and Matplotlib 3.10.9. To reproduce in a prepared environment run each command from the package root:

```sh
python -B -X utf8 supplement/check.py
python -B -X utf8 supplement/figures.py
latexmk -cd -pdf -interaction=nonstopmode -halt-on-error 07_final/reuleaux.tex
```

Use a normal interpreter with assertions enabled. `figures.py` writes `tent.pdf`, `pentagon.pdf` and `diagnostics.pdf` under `07_final/figures/`. It uses Matplotlib's noninteractive backend and a fixed PDF creation date. The third figure recomputes the fits; it does not read rounded table values. The supplied PDFs also allow compilation without Python. A current pdfLaTeX installation with Latin Modern, AMS packages, `mathtools`, `geometry`, `microtype`, `xcolor`, `graphicx`, `caption`, `fancyhdr` and `hyperref` suffices (tested on TeX Live 2026). Compiling twice from `07_final/` with `pdflatex` is another way to resolve the cross-references.

## Geometry and numbers

`geometry.py` stores three lists of disjoint intervals of outward-normal angle in radians. The indicator of their union in each sector is the discrepancy from the matched triangle, not the curvature radius itself. Reflection at the far end of an interval exchanges the two sine weights in the matching equations. `split(s,extra)` solves a scalar matching equation including an optional satellite. `insertions` solves all three nodal equations for signed shifts of the switches.

The standard support relations and area identity are given, for example, by Hynd, Propositions 2.5, 2.7 and 2.17 in arXiv:2303.04359v2 [1]. For radius 1 the boundary point is a fixed centre plus the normal unit vector. For radius 0 it stays at a vertex. `Body` concatenates these pieces from the initial position and derivative, checks closure, and stores centres for direct evaluation of the support. Areas are compared in three ways:

1. Integrate around the circular boundary.
2. Compute the shoelace area of the polygon of junctions and add the circular segments obtained from its chords.
3. Integrate the linear and quadratic Green terms on each defect interval. The inner Green integral is evaluated by sine primitives and the outer one by quadrature.

The first two calculations share arc reconstruction. The third uses only the input intervals. The code checks closure, arc counts, nodal values, sampled widths and area agreement, including an absolute area tolerance of `3e-12`.

### Rigid distance

For fixed rotation and translation the support difference on each common subdivision is a constant plus a first harmonic. Its extrema are at breakpoints or at stationary points obtained from the vector of coefficients. At each trial rotation `fit_angle` minimizes the maximum absolute error over translations by a scaled linear program (HiGHS). It then adds violated normals located by these analytic extrema. The exchange stopping tolerance in original units is `4e-9*raw + 3e-15`.

Here `raw` is the maximum error before the final rigid fit. Modulo triangle symmetry the rotation angle lies in $[-L,L]$. A better placement requires the distance between the two copies of the triangle to be at most `2*raw`. Averaging their support difference over three turns of $2L$ removes translation. Testing normals at half the rotation from a switch implies

$$
\cos((L-|\phi|)/2)\le \sin L+\sqrt3\,\mathrm{raw}.
$$

`rigid` searches the resulting window at 13 points and refines sampled minima. `angular_gap` also checks the entire window by subdivision. On each subinterval it minimizes a finite-normal linearization jointly over two translations and angular displacement, subtracting $r^2/(2\sqrt3)$ for angular half-width $r$ because $|H''|\le1/\sqrt3$. Directions at the trial optimizer are added on subdivision. This gives a lower test independent of the angular grid in exact arithmetic. `gap` is the difference between the fitted value and the lowest accepted lower test, clipped below at zero; the stopping threshold is `0.0002*best**1.5 + 2e-8*raw + 6e-15`. LP arithmetic, quadrature and the angle calculations are floating point, not rigorous enclosures. Rotations or translations of tied or nearly tied fits may differ across systems.

### Reading the output

The 20 bodies are seven split pentagons, five satellite heptagons, and two examples each of single and double interior insertions and of the two threefold families. `n` counts arcs; `excess` is absolute area excess; `rigid_d` is the fitted distance; `beta_eff` is $(d/\sin L-\Delta)/d^{3/2}$. The angle and the two translation components transform the reference triangle into the frame of the constructed body. The reference run in `supplement/numerics.txt` includes all nonzero parameters in Figure 3. Digits shown identify the run; they are not certified decimal places.

| Case | Parameter | Excess / fitted distance | Effective second coefficient |
|---|---:|---:|---:|
| Two short arcs | 0.0100 | 1.15278639 | 0.27283962 |
| Two short arcs | 0.0025 | 1.15424595 | 0.25766075 |
| Satellite of length $s^3$ | 0.0025 | 1.15501833 | −0.18012452 |

The predicted limits of the last column are approximately 0.252625 for the split and −0.184934 with the satellite. The insertion of length 0.012 at $L/3$ has `raw/d` about 2.12. The inradius comparison in Section 7 instead uses $L/2$. `layer_test` additionally samples 1,800 pairs of equal-mass indicators with seven disjoint intervals on each side (seed 716221). It integrates their quantile energies piecewise. This is a stress test, not a covering argument.

## Lean check and its limits

Use Lean `v4.36.0` with a built Mathlib checkout pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No project or dependency update is required. From the package root, substitute your existing Lake project path:

```sh
lake -d /path/to/mathlib-project env lean /absolute/path/to/supplement/Profile.lean
```

`Reuleaux.profile_bound` proves the algebraic upper bound for equation (5.2) under its real-variable constraints. `Reuleaux.quantile_bound` proves the inequality for the two normalized integrals in quantile coordinates and, in case of equality, deduces mass one and both mean displacements zero. The monotone displacements are defined on the closed interval using one-sided limits. For the integral estimate the formal argument compares $h(t)$ with $h(m/2)$ pointwise; the paper uses the equivalent covariance bound. `#check` and `#print axioms` for both declarations are included. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`; see `supplement/lean.txt`. The transfer to quantiles, selection of limiting profiles, geometric arguments and main theorem are not formalized.

## Provenance

OpenAI GPT-6.3 Astra (Max, via OpenCode, 27 December 2026) developed the analysis and wrote the paper and these programs. The task was to find the local optimal area-excess slope at fixed unit width for distance to the full rigid-motion orbit, with asymptotic equality cases. No external data or generated artwork are needed to reproduce the figures. The derivations and code are available for human scrutiny. Separate model contexts are not human peer review.

## Reference

[1] Ryan Hynd (2024). The Blaschke–Lebesgue theorem revisited. *Expositiones Mathematicae*. https://doi.org/10.1016/j.exmath.2024.125617
