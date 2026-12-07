module

public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

set_option maxSynthPendingDepth 3

/-!
# Challenge Declarations for MathOverflow 352267

Standalone public definitions and target theorem statements for the
formalization of MathOverflow question 352267 on the proportion of simplicial `d`-polytopes on
`n` labelled vertices.
-/

namespace Mathoverflow352267

/-! ### Public definitions -/

/-- A configuration `x : Fin n -> Fin d -> R` realizes a full-dimensional convex `d`-polytope on
`n` labelled vertices if its affine span is all of `Fin d -> R`, its points are pairwise distinct,
and no point lies in the convex hull of the remaining points. -/
def IsLabelledPolytope {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range x) = ⊤ ∧ Function.Injective x ∧
    ∀ i : Fin n, x i ∉ convexHull ℝ (x '' {j : Fin n | j ≠ i})

/-- A vertex subset `F : Finset (Fin n)` is a face of the polytope realized by `x` if some linear
functional obeys the upper bound `alpha` on every vertex and attains `alpha` precisely on `F`
(the zero functional gives both the empty face and the improper face `Finset.univ`). -/
def IsPolytopeFace {n d : ℕ} (x : Fin n → Fin d → ℝ) (F : Finset (Fin n)) : Prop :=
  ∃ (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (α : ℝ),
    (∀ i : Fin n, φ (x i) ≤ α) ∧ ∀ i : Fin n, i ∈ F ↔ φ (x i) = α

/-- The labelled combinatorial type (vertex-face incidence system) of `x`. -/
def faceLattice {n d : ℕ} (x : Fin n → Fin d → ℝ) : Set (Finset (Fin n)) :=
  {F : Finset (Fin n) | IsPolytopeFace x F}

/-- A facet of `x` is an inclusion-maximal proper face of `x`. -/
def IsPolytopeFacet {n d : ℕ} (x : Fin n → Fin d → ℝ) (F : Finset (Fin n)) : Prop :=
  IsPolytopeFace x F ∧ F ≠ Finset.univ ∧
    ∀ G : Finset (Fin n), IsPolytopeFace x G → G ≠ Finset.univ → F ⊆ G → F = G

/-- A realized labelled polytope `x` is simplicial if every proper face is affinely independent. -/
def IsSimplicialPolytope {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ F : Finset (Fin n), IsPolytopeFace x F → F ≠ Finset.univ →
    AffineIndependent ℝ (fun i : {j : Fin n // j ∈ F} => x i.1)

/-- The set of all combinatorial types of full-dimensional convex `d`-polytopes on `n` labelled
vertices. -/
def labelledPolytopeTypes (n d : ℕ) : Set (Set (Finset (Fin n))) :=
  {L : Set (Finset (Fin n)) |
    ∃ x : Fin n → Fin d → ℝ, IsLabelledPolytope x ∧ faceLattice x = L}

/-- The set of all combinatorial types of simplicial full-dimensional convex `d`-polytopes on `n`
labelled vertices. -/
def labelledSimplicialTypes (n d : ℕ) : Set (Set (Finset (Fin n))) :=
  {L : Set (Finset (Fin n)) |
    ∃ x : Fin n → Fin d → ℝ,
      IsLabelledPolytope x ∧ IsSimplicialPolytope x ∧ faceLattice x = L}

/-- The number `c(n, d)` of combinatorial types of full-dimensional convex `d`-polytopes on `n`
labelled vertices. -/
noncomputable def c (n d : ℕ) : ℕ :=
  (labelledPolytopeTypes n d).ncard

/-- The number `c_s(n, d)` of combinatorial types of simplicial full-dimensional convex
`d`-polytopes on `n` labelled vertices. -/
noncomputable def cs (n d : ℕ) : ℕ :=
  (labelledSimplicialTypes n d).ncard

/-- A vertex `i : Fin n` is a pyramid apex of `x` if the complementary vertex subset
`Finset.univ.erase i` is a face of `x`. -/
def IsPyramidApex {n d : ℕ} (x : Fin n → Fin d → ℝ) (i : Fin n) : Prop :=
  IsPolytopeFace x (Finset.univ.erase i)

/-- The set of pyramid apices of a labelled combinatorial type `L`. -/
def apexSet {n : ℕ} (L : Set (Finset (Fin n))) : Set (Fin n) :=
  {i : Fin n | Finset.univ.erase i ∈ L}

/-- A realized labelled polytope `x` is apex-free (not a pyramid over any proper face) if no
vertex is a pyramid apex. -/
def IsApexFreePolytope {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ i : Fin n, ¬ IsPyramidApex x i

/-- The set of combinatorial types of full-dimensional `d`-polytopes on `n` labelled vertices
having exactly `z` pyramid apices. -/
def labelledPolytopeTypesWithApexCount (n d z : ℕ) : Set (Set (Finset (Fin n))) :=
  {L : Set (Finset (Fin n)) |
    L ∈ labelledPolytopeTypes n d ∧ (apexSet L).ncard = z}

/-- The number of combinatorial types of full-dimensional `d`-polytopes on `n` labelled vertices
with exactly `z` pyramid apices. -/
noncomputable def cWithApexCount (n d z : ℕ) : ℕ :=
  (labelledPolytopeTypesWithApexCount n d z).ncard

/-- The number `c_0(d + 3)` of combinatorial types of apex-free full-dimensional `d`-polytopes on
`d + 3` labelled vertices (indexed by `d` via `cApexFree (d + 3) d`). -/
noncomputable def cApexFree (n d : ℕ) : ℕ :=
  cWithApexCount n d 0

/-- A ray partition `B : ZMod (2 * r) -> Finset (Fin m)` is a contracted two-dimensional standard
Gale diagram on `m` labelled vertices with `r` diameters if `r >= 2`, the sets `B j` partition
`Fin m`, every diameter `{j, j + r}` is occupied, no two cyclically adjacent rays `j, j + 1` are
both empty, and every open semicircle `{j + 1, ..., j + r - 1}` carries at least two labels. -/
def IsStandardGaleDiagram {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m)) : Prop :=
  2 ≤ r ∧
    (∀ j₁ j₂ : ZMod (2 * r), j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
    (∀ a : Fin m, ∃ j : ZMod (2 * r), a ∈ B j) ∧
    (∀ j : ZMod (2 * r), (B j).Nonempty ∨ (B (j + (r : ZMod (2 * r)))).Nonempty) ∧
    (∀ j : ZMod (2 * r), (B j).Nonempty ∨ (B (j + 1)).Nonempty) ∧
    ∀ j : ZMod (2 * r),
      2 ≤ ∑ t ∈ Finset.Ico 1 r, (B (j + (t : ZMod (2 * r)))).card

/-- A contracted two-dimensional standard Gale diagram is simplicial if no diameter carries labels
on both opposite rays. -/
def IsSimplicialGaleDiagram {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m)) : Prop :=
  IsStandardGaleDiagram r B ∧
    ∀ j : ZMod (2 * r), ¬ ((B j).Nonempty ∧ (B (j + (r : ZMod (2 * r)))).Nonempty)

/-- Two ray partitions indexed by `ZMod (2 * r)` are dihedrally equivalent if they lie in the same
orbit of the dihedral group `D_{2r}` of order `4 r` generated by rotations and reflections. -/
def DihedralGaleEquiv {m r : ℕ} (B₁ B₂ : ZMod (2 * r) → Finset (Fin m)) : Prop :=
  ∃ (s : ZMod (2 * r)) (rev : Bool),
    ∀ j : ZMod (2 * r), B₂ j = B₁ (if rev then s - j else s + j)

/-- The number of labelled contracted two-dimensional standard Gale diagrams on `Fin m` with `r`
diameters (prior to quotienting by the free `D_{2r}`-action of size `4 r`). -/
noncomputable def standardGaleCount (m r : ℕ) : ℕ :=
  {B : ZMod (2 * r) → Finset (Fin m) | IsStandardGaleDiagram r B}.ncard

/-- Stirling numbers of the second kind `S(n, k)`, counting partitions of an `n`-element set into
`k` nonempty blocks. -/
def stirlingSecond : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirlingSecond n k + (k + 1) * stirlingSecond n (k + 1)

/-- Explicit closed-form integer formula for `c_s(n, n - 3)` (`n >= 5`). -/
def simplicialCorankThreeFormula (n : ℕ) : ℕ :=
  (stirlingSecond n 3 + Nat.choose n 2 - n * stirlingSecond (n - 1) 2) +
    ∑ m ∈ Finset.Icc 2 ((n - 1) / 2),
      (Nat.factorial (2 * m) / 2) * stirlingSecond n (2 * m + 1)

/-- Closed-form exponential generating function of `c_s(n, n - 3)` (`n >= 5`), defined for
`|x| < log 2`. -/
noncomputable def simplicialCorankThreeEGF (x : ℝ) : ℝ :=
  let u : ℝ := Real.exp x - 1;
  -(1 / 4) * Real.log (2 - Real.exp x) + x / 4 - u / 2 -
    (x / 2) * u ^ 2 + (x ^ 2 / 2) * u - x ^ 3 / 6

/-- Exponential generating coefficients `m! * [x^m] (u + u^2 + u^3)^k` for `u = exp x - 1`,
counting ordered `k`-tuples of nonempty blocks of types `u`, `u^2`, and `u^3` on `m` labels. -/
def tribonacciBlockCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, m =>
      ∑ j ∈ Finset.Icc 1 m,
        Nat.choose m j * (3 ^ j + 2 - 2 * 2 ^ j) * tribonacciBlockCoeff k (m - j)

/-- Explicit closed-form integer formula for the apex-free count `c_0(m) = cApexFree m (m - 3)`
(`m >= 5`). -/
def apexFreeCorankThreeFormula (m : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 m, tribonacciBlockCoeff k m / k) / 4 +
    Nat.choose m 2 * (1 + 9 * stirlingSecond (m - 2) 2 + 6 * stirlingSecond (m - 2) 3) -
    (2 ^ (m - 2) + 3 * stirlingSecond m 3 +
      m * (stirlingSecond (m - 1) 2 + 12 * stirlingSecond (m - 1) 3 +
        36 * stirlingSecond (m - 1) 4 + 60 * stirlingSecond (m - 1) 5) +
      6 * Nat.choose m 3)

/-- Explicit closed-form integer formula for `c(n, n - 3)` (`n >= 5`) obtained by binomial
convolution of `apexFreeCorankThreeFormula` over all pyramid-apex sets of size `0 <= z <= n - 5`. -/
def generalCorankThreeFormula (n : ℕ) : ℕ :=
  ∑ z ∈ Finset.range (n - 4), Nat.choose n z * apexFreeCorankThreeFormula (n - z)

/-- The entire `13`-term correction polynomial in `(x, exp x - 1)` accounting for the `r = 1`
trace term and the exact half-plane vertex constraint at `r in {2, 3, 4}`. -/
noncomputable def galeSmallCorrection (x : ℝ) : ℝ :=
  let u : ℝ := Real.exp x - 1;
  -(1 / 2) * u - (1 / 4) * u ^ 2 - (1 / 2) * u ^ 3 -
    x * ((1 / 2) * u ^ 2 + 2 * u ^ 3 + (3 / 2) * u ^ 4 + (1 / 2) * u ^ 5) +
    x ^ 2 * ((1 / 2) * u + (9 / 4) * u ^ 2 + (1 / 2) * u ^ 3) -
    x ^ 3 * (1 / 6 + u) + (1 / 8) * x ^ 4

/-- Closed-form exponential generating function of the apex-free count `c_0(m)` (`m >= 5`),
convergent on `|x| < log (1 + u_*)`. -/
noncomputable def apexFreeCorankThreeEGF (x : ℝ) : ℝ :=
  let u : ℝ := Real.exp x - 1;
  -(1 / 4) * Real.log (1 - u - u ^ 2 - u ^ 3) + x / 4 + galeSmallCorrection x

/-- Closed-form exponential generating function `exp x * C_0(x)` of `c(n, n - 3)` (`n >= 5`),
convergent on `|x| < log (1 + u_*)`. -/
noncomputable def generalCorankThreeEGF (x : ℝ) : ℝ :=
  Real.exp x * apexFreeCorankThreeEGF x

/-- The inverse Tribonacci constant `u_* approx 0.543689012692`, characterized as the unique real
root of `u^3 + u^2 + u = 1`. -/
noncomputable def invTribonacci : ℝ :=
  sInf {u : ℝ | 0 < u ∧ 1 ≤ u + u ^ 2 + u ^ 3}

/-- The dominant exponential generating function singularity `x_* = log (1 + u_*)` of labelled
`(d + 3)`-vertex `d`-polytopes (`x_* approx 0.434175014665`). -/
noncomputable def galeSingularity : ℝ :=
  Real.log (1 + invTribonacci)

/-- The exponential decay base `rho_* = log (1 + u_*) / log 2` of the simplicial proportion
`c_s(d + 3, d) / c(d + 3, d)` (`rho_* approx 0.626382140536`). -/
noncomputable def simplicialRatioBase : ℝ :=
  galeSingularity / Real.log 2

/-- The leading constant prefactor `C_* = 1 / (1 + u_*)` of the simplicial proportion
`c_s(d + 3, d) / c(d + 3, d)` (`C_* approx 0.647798871261`), also equal to the asymptotic
proportion of apex-free `(d + 3)`-vertex `d`-polytopes. -/
noncomputable def simplicialRatioPrefactor : ℝ :=
  1 / (1 + invTribonacci)


/-! ### Exported main theorems -/

/-- A full-dimensional convex `d`-polytope on `n` labelled vertices is simplicial (every proper
face is affinely independent) if and only if every facet contains exactly `d` vertices. -/
theorem simplicial_iff_facet_card {n d : ℕ} {x : Fin n → Fin d → ℝ}
    (hx : IsLabelledPolytope x) :
    IsSimplicialPolytope x ↔ ∀ F : Finset (Fin n), IsPolytopeFacet x F → F.card = d := by
  sorry

/-- Pyramid-apex characterization and binomial decomposition of labelled combinatorial types by
pyramid-apex count `z`. -/
theorem pyramid_apex_decomposition {n d : ℕ} :
    (∀ (x : Fin n → Fin d → ℝ) (i : Fin n),
      IsPyramidApex x i ↔ i ∈ apexSet (faceLattice x)) ∧
    (∀ x : Fin n → Fin d → ℝ,
      IsApexFreePolytope x ↔ apexSet (faceLattice x) = ∅) ∧
    (∀ z : ℕ, z ≤ d →
      cWithApexCount n d z = Nat.choose n z * cApexFree (n - z) (d - z)) ∧
    c n d = ∑ z ∈ Finset.range (n + 1), cWithApexCount n d z := by
  sorry

/-- Exact labelled counts and limiting simplicial proportion `1` in corank `1` (`n = d + 1`,
simplices) and in fixed dimension `d = 2` (`c_s(n, 2) = c(n, 2) = (n - 1)! / 2` for `n >= 3`). -/
theorem corank_one_and_fixed_dim_two :
    (∀ d : ℕ, cs (d + 1) d = 1 ∧ c (d + 1) d = 1) ∧
    Filter.Tendsto (fun d : ℕ => (cs (d + 1) d : ℝ) / (c (d + 1) d : ℝ))
      Filter.atTop (nhds 1) ∧
    (∀ n : ℕ, 3 ≤ n → cs n 2 = (n - 1).factorial / 2 ∧ c n 2 = (n - 1).factorial / 2) ∧
    Filter.Tendsto (fun n : ℕ => (cs n 2 : ℝ) / (c n 2 : ℝ)) Filter.atTop (nhds 1) := by
  sorry

/-- Exact closed-form labelled counts for `(d + 2)`-vertex `d`-polytopes (`d >= 2`) and the sharp
exponential asymptotic `c_s(d + 2, d) / c(d + 2, d) ~ (4 / 9) * (2 / 3)^d -> 0`. -/
theorem corank_two_exact_and_asymptotic :
    (∀ d : ℕ, 2 ≤ d →
      cs (d + 2) d = 2 ^ (d + 1) - d - 3 ∧
      2 * c (d + 2) d + (d + 4) * 2 ^ (d + 2) = 3 ^ (d + 2) + 1 + (d + 2) * (d + 3)) ∧
    Filter.Tendsto
      (fun d : ℕ => ((cs (d + 2) d : ℝ) / (c (d + 2) d : ℝ)) / ((4 / 9 : ℝ) * (2 / 3 : ℝ) ^ d))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun d : ℕ => (cs (d + 2) d : ℝ) / (c (d + 2) d : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- Reduction of labelled `(d + 3)`-vertex `d`-polytopes (`d >= 2`) to free `D_{2r}`-orbits (each
of cardinality `4 * r`) of contracted two-dimensional standard Gale diagrams, together with the
simplicial restriction and the pyramid-apex binomial convolution. -/
theorem corank_three_standard_gale_reduction :
    (∀ (m r : ℕ) (B₀ : ZMod (2 * r) → Finset (Fin m)),
      5 ≤ m → IsStandardGaleDiagram r B₀ →
      {B : ZMod (2 * r) → Finset (Fin m) | DihedralGaleEquiv B₀ B}.ncard = 4 * r) ∧
    (∀ m : ℕ, 5 ≤ m →
      (∀ r : ℕ, 4 * r ∣ standardGaleCount m r) ∧
      cApexFree m (m - 3) = ∑ r ∈ Finset.Icc 2 m, standardGaleCount m r / (4 * r) ∧
      cs m (m - 3) = ∑ r ∈ Finset.Icc 2 m,
        {B : ZMod (2 * r) → Finset (Fin m) | IsSimplicialGaleDiagram r B}.ncard / (4 * r)) ∧
    ∀ d : ℕ, 2 ≤ d →
      c (d + 3) d = ∑ z ∈ Finset.range (d - 1),
        Nat.choose (d + 3) z * cApexFree (d + 3 - z) (d - z) := by
  sorry

/-- Exact closed-form Stirling sum and exponential generating function `simplicialCorankThreeEGF`
for labelled simplicial `(d + 3)`-vertex `d`-polytopes `c_s(d + 3, d)` (`d >= 2`). -/
theorem corank_three_simplicial_exact_and_egf :
    (∀ d : ℕ, 2 ≤ d → cs (d + 3) d = simplicialCorankThreeFormula (d + 3)) ∧
    ∀ x : ℝ, |x| < Real.log 2 →
      HasSum (fun n : ℕ =>
        (if 5 ≤ n then (cs n (n - 3) : ℝ) else 0) * x ^ n / (n.factorial : ℝ))
        (simplicialCorankThreeEGF x) := by
  sorry

/-- Exact closed-form integer formula and logarithmic Tribonacci exponential generating function
`apexFreeCorankThreeEGF` for labelled apex-free `(d + 3)`-vertex `d`-polytopes (`d >= 2`). -/
theorem corank_three_apex_free_exact_and_egf :
    (∀ d : ℕ, 2 ≤ d → cApexFree (d + 3) d = apexFreeCorankThreeFormula (d + 3)) ∧
    ∀ x : ℝ, |x| < galeSingularity →
      HasSum (fun m : ℕ =>
        (if 5 ≤ m then (cApexFree m (m - 3) : ℝ) else 0) * x ^ m / (m.factorial : ℝ))
        (apexFreeCorankThreeEGF x) := by
  sorry

/-- Exact closed-form formula and exponential generating function
`generalCorankThreeEGF x = exp x * apexFreeCorankThreeEGF x` for all labelled `(d + 3)`-vertex
`d`-polytopes `c(d + 3, d)` (`d >= 2`). -/
theorem corank_three_general_exact_and_egf :
    (∀ d : ℕ, 2 ≤ d → c (d + 3) d = generalCorankThreeFormula (d + 3)) ∧
    ∀ x : ℝ, |x| < galeSingularity →
      HasSum (fun n : ℕ =>
        (if 5 ≤ n then (c n (n - 3) : ℝ) else 0) * x ^ n / (n.factorial : ℝ))
        (generalCorankThreeEGF x) := by
  sorry

/-- Exact low-dimensional evaluations of `c_s(d + 3, d)`, `c_0(d + 3)`, and `c(d + 3, d)` for
`d = 2, 3, 4, 5` (`n = 5, 6, 7, 8`). -/
theorem corank_three_small_dimensions :
    (cs 5 2 = 12 ∧ cs 6 3 = 195 ∧ cs 7 4 = 2145 ∧ cs 8 5 = 23170) ∧
    (cApexFree 5 2 = 12 ∧ cApexFree 6 3 = 1155 ∧ cApexFree 7 4 = 36270 ∧
      cApexFree 8 5 = 820225) ∧
    (c 5 2 = 12 ∧ c 6 3 = 1227 ∧ c 7 4 = 44607 ∧ c 8 5 = 1143397) := by
  sorry

/-- Defining cubic uniqueness of `invTribonacci` (`u_* + u_*^2 + u_*^3 = 1`) and certified
five-decimal enclosures for `u_*`, `x_* = log (1 + u_*)`, `rho_* = x_* / log 2`, and
`C_* = 1 / (1 + u_*)`. -/
theorem asymptotic_constants_and_bounds :
    invTribonacci + invTribonacci ^ 2 + invTribonacci ^ 3 = 1 ∧
    (∀ u : ℝ, u + u ^ 2 + u ^ 3 = 1 → u = invTribonacci) ∧
    ((543689 : ℝ) / 1000000 < invTribonacci ∧ invTribonacci < (543690 : ℝ) / 1000000) ∧
    ((43417 : ℝ) / 100000 < galeSingularity ∧ galeSingularity < (43418 : ℝ) / 100000) ∧
    ((62638 : ℝ) / 100000 < simplicialRatioBase ∧ simplicialRatioBase < (62639 : ℝ) / 100000) ∧
    ((64779 : ℝ) / 100000 < simplicialRatioPrefactor ∧
      simplicialRatioPrefactor < (64780 : ℝ) / 100000) := by
  sorry

/-- Exponential-error asymptotics for `c_s(d + 3, d)` and `c_0(d + 3)` together with the sharp
second-order asymptotic expansion of `c(d + 3, d)` as `d -> infty`. -/
theorem corank_three_simplicial_and_general_asymptotics :
    (∃ K₁ : ℝ, 0 < K₁ ∧ ∀ d : ℕ, 2 ≤ d →
      |(cs (d + 3) d : ℝ) / (((d + 2).factorial : ℝ) / (4 * (Real.log 2) ^ (d + 3))) - 1| ≤
        K₁ * (3 / 4 : ℝ) ^ (d + 3)) ∧
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ d : ℕ, 2 ≤ d →
      |(cApexFree (d + 3) d : ℝ) /
        (((d + 2).factorial : ℝ) / (4 * galeSingularity ^ (d + 3))) - 1| ≤
        K₂ * (9 / 10 : ℝ) ^ (d + 3)) ∧
    ∃ K₃ : ℝ, 0 < K₃ ∧ ∀ d : ℕ, 2 ≤ d →
      |(c (d + 3) d : ℝ) /
        (((1 + invTribonacci) / 4) * ((d + 2).factorial : ℝ) / galeSingularity ^ (d + 3)) -
        (1 + galeSingularity / ((d : ℝ) + 3))| ≤ K₃ / ((d : ℝ) + 3) ^ 2 := by
  sorry

/-- Limiting `Poisson(x_*)` distribution of the number of pyramid apices in a uniformly random
labelled `(d + 3)`-vertex `d`-polytope (`exp (-x_*) = 1 / (1 + u_*) = simplicialRatioPrefactor`). -/
theorem corank_three_poisson_apex_distribution (z : ℕ) :
    Filter.Tendsto (fun d : ℕ => (cWithApexCount (d + 3) d z : ℝ) / (c (d + 3) d : ℝ))
      Filter.atTop (nhds (simplicialRatioPrefactor * galeSingularity ^ z / (z.factorial : ℝ))) := by
  sorry

/-- Sharp second-order asymptotic expansion, leading asymptotic equivalence, and `d`-th root decay
rate `rho_* = log (1 + u_*) / log 2` for the simplicial proportion `c_s(d + 3, d) / c(d + 3, d)`. -/
theorem corank_three_proportion_second_order_asymptotic :
    (∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 2 ≤ d →
      |((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) /
        (simplicialRatioPrefactor * simplicialRatioBase ^ (d + 3)) -
        (1 - galeSingularity / ((d : ℝ) + 3))| ≤ K / ((d : ℝ) + 3) ^ 2) ∧
    Filter.Tendsto (fun d : ℕ =>
      ((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) /
        (simplicialRatioPrefactor * simplicialRatioBase ^ (d + 3)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun d : ℕ =>
      ((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) ^ (1 / (d : ℝ)))
      Filter.atTop (nhds simplicialRatioBase) := by
  sorry

/-- Main resolution of MathOverflow question 352267 in the labelled model: the proportion
`c_s(d + 3, d) / c(d + 3, d)` of combinatorial types of simplicial `d`-polytopes among all
full-dimensional convex `d`-polytopes on `d + 3` labelled vertices tends to `0` as `d -> infty`. -/
theorem corank_three_proportion_tendsto_zero :
    Filter.Tendsto (fun d : ℕ => (cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end Mathoverflow352267

end
