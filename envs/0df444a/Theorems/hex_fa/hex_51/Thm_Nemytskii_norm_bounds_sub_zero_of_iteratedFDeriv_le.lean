-- Prove2me | Theorems.hex_fa.hex_51.Thm_Nemytskii_norm_bounds_sub_zero_of_iteratedFDeriv_le
-- name    : Nemytskii.norm_bounds_sub_zero_of_iteratedFDeriv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-17T22:08:15.118624+00:00
-- url     : https://prove2.me/theorems/fa51c365-8dc5-5f44-93d2-183b6926c60b
-- title:
--   First- and second-order bounds for f(p,a) − f(p,0)
-- statement:
--   Let $\Lambda, E, F$ be real normed spaces, $S \subseteq \Lambda$ and $B \subseteq E$ open and convex with $0 \in B$, and $f : \Lambda \times E \to F$ of class $C^3$ on $S \times B$ with $\|D^k f\| \le K$ on $S \times B$ for $k = 1, 2, 3$. Let $p \in S$, $a \in B$ and $(dp, da) \in \Lambda \times E$. Then
--   1. $\|f(p,a) - f(p,0)\| \le K\|a\|$;
--   2. $\|Df(p,a)(dp,da) - Df(p,0)(dp,0)\| \le K\|a\|\|dp\| + K\|da\|$;
--   3. if moreover $p + dp \in S$ and $a + da \in B$, then
--   $$\big\|[f(p+dp,a+da) - f(p+dp,0)] - [f(p,a) - f(p,0)] - [Df(p,a)(dp,da) - Df(p,0)(dp,0)]\big\| \le K\|dp\|^2\|a\| + K\|da\|^2 + K\|dp\|\|da\| .$$
--
--   **Role.** Pointwise estimates for the nonlinearity $(p,a) \mapsto f(p,a) - f(p,0)$, whose value, derivative and remainder are all controlled by $\|a\|$ or $\|da\|$; this is what makes the associated superposition operator act into $L^p$ of an infinite measure.
--
--   **Formalization Note.** $\Lambda \times E$ carries the sup norm; $D^k f$ is `iteratedFDeriv ℝ k f` and $Df$ is `fderiv ℝ f`.
-- source:
--   Standard calculus in normed spaces (mean value inequality, Taylor's formula)

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Bounds for `a ↦ f(p, a) - f(p, 0)`.** Let `S ⊆ Λ`, `B ⊆ E` be open convex with `0 ∈ B`,
and `f` a `C³` map on `S × B` whose derivatives of orders `1, 2, 3` are bounded by `K`. For
`p ∈ S`, `a ∈ B` and any `(dp, da)`:
(i) `‖f(p, a) - f(p, 0)‖ ≤ K ‖a‖`;
(ii) `‖Df(p, a)(dp, da) - Df(p, 0)(dp, 0)‖ ≤ K ‖a‖ ‖dp‖ + K ‖da‖`;
(iii) if also `p + dp ∈ S` and `a + da ∈ B`, the first-order remainder of
`(p, a) ↦ f(p, a) - f(p, 0)` at `(p, a)` in the direction `(dp, da)` has norm at most
`K ‖dp‖² ‖a‖ + K ‖da‖² + K ‖dp‖ ‖da‖`. -/
theorem norm_bounds_sub_zero_of_iteratedFDeriv_le {Λ E F : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S : Set Λ} {B : Set E} (hS : IsOpen S) (hSc : Convex ℝ S) (hB : IsOpen B)
    (hBc : Convex ℝ B) {f : Λ × E → F} (hf : ContDiffOn ℝ 3 f (S ×ˢ B)) {K : ℝ}
    (hK : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ w ∈ S ×ˢ B, ‖iteratedFDeriv ℝ k f w‖ ≤ K)
    (h0 : (0 : E) ∈ B) {p dp : Λ} {a da : E} (hp : p ∈ S) (ha : a ∈ B) :
    ‖f (p, a) - f (p, 0)‖ ≤ K * ‖a‖ ∧
      ‖fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0)‖ ≤ K * ‖a‖ * ‖dp‖ + K * ‖da‖ ∧
      (p + dp ∈ S → a + da ∈ B → ‖(f (p + dp, a + da) - f (p + dp, 0)) - (f (p, a) - f (p, 0)) -
          (fderiv ℝ f (p, a) (dp, da) - fderiv ℝ f (p, 0) (dp, 0))‖ ≤
        K * ‖dp‖ ^ 2 * ‖a‖ + K * ‖da‖ ^ 2 + K * ‖dp‖ * ‖da‖) := by
  sorry

end Nemytskii
