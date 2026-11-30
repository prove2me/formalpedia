-- Prove2me | Definitions.hex_4f.hex_d9.Def_Shared_CliffordTorusAreaRefutation
-- name    : Shared_CliffordTorusAreaRefutation
-- status  : Definition
-- author  : @raver1975
-- created : 2026-09-08T07:35:19.703993+00:00
-- url     : https://prove2.me/theorems/4fd98d74-aeab-4895-bb16-cd2ff371f910
-- title:
--   Aether Catalog definitions — Shared_CliffordTorusAreaRefutation
-- statement:
--   Definition bundle for the Aether Catalog module `Shared.CliffordTorusAreaRefutation`, transplanted by skeleton subtraction; supplies the types and constants the catalog's theorems import.

-- Def bundle generated from Shared/CliffordTorusAreaRefutation.lean by skeleton subtraction
import Mathlib

/-!
# Hopf-invariant tori in `S³`: the Clifford torus maximizes, and does not minimize, area

`FourthDimensionPlayground.clifford_torus_equator` identifies the Clifford torus
`|z| = |w|` inside the unit three-sphere as the Hopf preimage of the equator of
`S²`.  A Phase-A conjecture proposed that, among embedded tori of `S³` invariant
under the diagonal circle action and separating the two coordinate circles, the
Clifford torus *uniquely minimizes area*.

This file refutes that conjecture inside the most natural test family — the
Hopf-invariant flat tori
`T r = { (z, w) : ‖z‖ = r, ‖w‖ = √(1 - r²) }`, `0 < r < 1` — and proves the
corrected statement: the Clifford torus is the unique **maximizer** of area in
this family, while the area infimum over the family is `0`, so no minimizer
exists at all.

The area is not postulated: it is computed from the first fundamental form of the
explicit parametrization `(s, t) ↦ (r e^{is}, √(1-r²) e^{it})`, whose tangent
vectors are verified to be genuine derivatives (`hasDerivAt_param_fst`,
`hasDerivAt_param_snd`), and then integrated over the fundamental square.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer):
Diagonal-circle-invariant tori separating the two coordinate circles form a
one-parameter family `T r`; the conjecture predicts the Clifford torus `r = √2/2`
to be the unique area minimizer.

Experiment (Experimenter):
The induced metric of the parametrization is `E = r²`, `F = 0`, `G = 1 - r²`,
hence `area (T r) = 4π² r √(1 - r²)`.  Numerically: `r = 0.7071 → 19.739`,
`r = 0.5 → 17.093`, `r = 0.1 → 3.929`, `r = 0.01 → 0.395`.  The value at the
Clifford parameter is the *largest*, not the smallest, and the family's areas
tend to `0`.

Analysis (Analyst):
By AM–GM, `r √(1 - r²) ≤ 1/2` with equality exactly at `r² = 1/2`, so the
Clifford torus is the unique maximizer, of area `2π²`.  The conjecture is
therefore false as stated; what is true (Marques–Neves) is minimality among
*minimal* tori, i.e. a constrained problem, and the correct unconstrained
extremal property of the Clifford torus in this symmetry class is maximality.
The failure is of type "false as stated / needs a different variational class",
not "true but hard".

Critique (Critic):
The refutation is not vacuous: every `T r` with `0 < r < 1` is a genuine embedded
torus in `S³` (`param_mem_sphere`), is invariant under the diagonal circle action
(`param_diagonal_invariant`), and separates the two coordinate circles in the
concrete sense that the first coordinate circle has `‖z‖ = 1 > r` while the
second has `‖z‖ = 0 < r` (`torus_separates_coordinate_circles`).  The degenerate
parameters `r = 0, 1` are excluded, and the area is derived rather than assumed.

Synthesis (Principal Investigator):
Within the Hopf-symmetric class, area is the single function `4π² r √(1-r²)`;
its unique interior critical point is the Clifford torus, and it is a maximum.
Any correct extremality statement for the Clifford torus must therefore be
constrained (minimal surfaces, Willmore energy) rather than a plain area
minimization.
-- !-- Lab Notes -- !--
-/

open Complex Real ComplexConjugate intervalIntegral

namespace CliffordTorusArea

noncomputable section

/-- The circle of radius `a` in `ℂ`, parametrized by angle. -/
def circleMap' (a s : ℝ) : ℂ := (a : ℂ) * Complex.exp (s * Complex.I)

/-- The Hopf-invariant flat torus `T r ⊂ S³`. -/
def IsTorusPoint (r : ℝ) (z w : ℂ) : Prop := ‖z‖ = r ∧ ‖w‖ = Real.sqrt (1 - r ^ 2)

/-- Explicit parametrization of `T r` by the square `(s, t)`. -/
def param (r s t : ℝ) : ℂ × ℂ := (circleMap' r s, circleMap' (Real.sqrt (1 - r ^ 2)) t)

/-- Candidate tangent vector in the `s`-direction. -/
def tangentS (r s : ℝ) : ℂ × ℂ := ((r : ℂ) * Complex.I * Complex.exp (s * Complex.I), 0)

/-- Candidate tangent vector in the `t`-direction. -/
def tangentT (r t : ℝ) : ℂ × ℂ :=
  (0, ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) * Complex.I * Complex.exp (t * Complex.I))

/-- The real (Euclidean) inner product of `ℂ² ≅ ℝ⁴`. -/
def innerR (a b : ℂ × ℂ) : ℝ := (a.1 * conj b.1).re + (a.2 * conj b.2).re

/-! ### The parametrization and its derivatives -/









/-! ### The first fundamental form -/





/-! ### Area of the Hopf-invariant tori -/

/-- Area of the torus `T r`, as the integral of `√(EG - F²)` over the fundamental
square of the parametrization. -/
def area (r : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..(2 * π), ∫ t in (0:ℝ)..(2 * π),
    Real.sqrt (innerR (tangentS r s) (tangentS r s) * innerR (tangentT r t) (tangentT r t)
      - innerR (tangentS r s) (tangentT r t) ^ 2)





/-! ### Refutation of the minimality conjecture -/

/-- Formal statement of the conjecture: the Clifford torus minimizes area among the
Hopf-invariant tori separating the two coordinate circles. -/
def CliffordMinimizesArea : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → area (Real.sqrt 2 / 2) ≤ area r




/-! ### Criticality: what the Clifford parameter really satisfies -/




end

end CliffordTorusArea


