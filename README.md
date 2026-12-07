# mathoverflow-352267

Lean 4 formalization resolving the diagonal limit in [MathOverflow question 352267](https://mathoverflow.net/questions/352267) (posed by Guillermo Pineda-Villavicencio, with full-dimensionality clarified in discussion with M. Winter) on the asymptotic proportion `c_s(n, d) / c(n, d)` of combinatorial types of simplicial `d`-polytopes among all full-dimensional convex `d`-polytopes on `n` labelled vertices along `n = d + 3`, together with exact labelled enumeration and asymptotic laws for `n = d + 1`, fixed `d = 2`, `n = d + 2`, and `n = d + 3`.

## Main results

- **Diagonal limit resolution and second-order proportion law** (`corank_three_proportion_tendsto_zero`, `corank_three_proportion_second_order_asymptotic`, `Mathoverflow352267.lean#L8439`, `Mathoverflow352267.lean#L8456`): proves `lim_{d -> infty} c_s(d + 3, d) / c(d + 3, d) = 0`, the `d`-th root limit `lim_{d -> infty} (c_s(d + 3, d) / c(d + 3, d))^(1 / d) = rho_*`, and the second-order expansion `c_s(d + 3, d) / c(d + 3, d) = C_* * rho_*^(d + 3) * (1 - x_* / (d + 3) + O((d + 3)^(-2)))`, where `u_* approx 0.543689` is the unique real root of `u^3 + u^2 + u = 1`, `x_* = log (1 + u_*) approx 0.434175`, `rho_* = x_* / log 2 approx 0.626382`, and `C_* = 1 / (1 + u_*) approx 0.647799`.
- **Individual corank-three asymptotics, constant enclosures, and Poisson apex law** (`asymptotic_constants_and_bounds`, `corank_three_simplicial_and_general_asymptotics`, `corank_three_poisson_apex_distribution`): establishes five-decimal rational enclosures for `u_*`, `x_*`, `rho_*`, and `C_*`, exponential-error asymptotics `c_s(d + 3, d) = ((d + 2)! / (4 * (log 2)^(d + 3))) * (1 + O((3 / 4)^(d + 3)))` and `c_0(d + 3) = ((d + 2)! / (4 * x_*^(d + 3))) * (1 + O((9 / 10)^(d + 3)))`, the second-order asymptotic for `c(d + 3, d)`, and the limiting `Poisson(x_*)` distribution of pyramid-apex counts.
- **Contracted two-dimensional standard Gale reduction, exact formulas, and exponential generating functions** (`corank_three_standard_gale_reduction`, `corank_three_simplicial_exact_and_egf`, `corank_three_apex_free_exact_and_egf`, `corank_three_general_exact_and_egf`, `corank_three_small_dimensions`): reduces labelled apex-free `(d + 3)`-vertex `d`-polytopes (`d >= 2`) to free `D_{2r}`-orbits of size `4 * r` of contracted two-dimensional standard Gale diagrams, derives closed-form integer formulas and convergent exponential generating functions for `c_s(d + 3, d)`, `c_0(d + 3)`, and `c(d + 3, d)`, and evaluates `d = 2, 3, 4, 5` (`c_s = 12, 195, 2145, 23170`; `c_0 = 12, 1155, 36270, 820225`; `c = 12, 1227, 44607, 1143397`).
- **Simpliciality criterion, pyramid apex decomposition, and baseline regimes** (`simplicial_iff_facet_card`, `pyramid_apex_decomposition`, `corank_one_and_fixed_dim_two`, `corank_two_exact_and_asymptotic`): proves equivalence between proper-face affine independence and facet cardinality `d`, binomial decomposition by pyramid-apex count, `c_s(d + 1, d) = c(d + 1, d) = 1` (`lim = 1`), `c_s(n, 2) = c(n, 2) = (n - 1)! / 2` (`n >= 3`, `lim = 1`), and exact corank-two counts with `c_s(d + 2, d) / c(d + 2, d) ~ (4 / 9) * (2 / 3)^d -> 0`. Companion fixed-dimension (`d >= 4`) and higher-corank (`n - d >= 4`) questions remain open (Section 1.3 of the companion paper).

## Repository layout

- `Mathoverflow352267.lean` -- complete self-contained formalization (`0` `sorry`, `0` custom axioms, `1` Mathlib import, `32` public definitions, `14` exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- theorem-statement interface and configuration for independent kernel verification with `comparator`.
- `paper/mathoverflow_352267.tex`, `paper/mathoverflow_352267.pdf` -- companion AMS exposition with full proofs and line-number index.
- `formalization.yaml` -- Palomar `v0.4` formalization metadata and declaration alignment.
- `docbuild/` -- documentation build configuration (`doc-gen4`).

## Build and verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

All exported theorems depend only on the standard Lean 4 axioms `propext`, `Classical.choice`, and `Quot.sound`.

## License and registry

Licensed under Apache-2.0 (`LICENSE`). Metadata conforms to the Palomar registry specification (<https://submit.palomar-registry.org/>).
