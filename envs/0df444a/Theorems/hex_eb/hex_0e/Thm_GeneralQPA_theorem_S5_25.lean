-- Prove2me | Theorems.hex_eb.hex_0e.Thm_GeneralQPA_theorem_S5_25
-- name    : GeneralQPA.theorem_S5_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:28.38348+00:00
-- url     : https://prove2.me/theorems/eb0e44bd-f862-5cbf-a661-f180c51c1196
-- title:
--   Theorem S5.25 (corrected: each upper bound assumes its constrained Schur polynomial is positive) — splitting Weyl averages of products over complementary gYDs
-- statement:
--   Let $[\nu]_g\subseteq[\lambda]_g$, $[\mu]_g=[\lambda]_g\setminus[\nu]_g$, $p\in\mathbb R^d_{\ge0}$, and nonnegative functions with $F(\{w\}_g)=F|_{[\nu]_g}(\{w|_{[\nu]_g}\}_g)\,F|_{[\mu]_g}(\{w|_{[\mu]_g}\}_g)$. Let $x_{\min}=x(\{lw|_{[\mu]_g}\}_g)$ and $x_{\max}=x(\{hw|_{[\mu]_g}\}_g)$. If $F|_{[\nu]_g}$ is nondecreasing in every entry, then
--
--   $$\langle F|_{[\nu]_g}\rangle_{W(p,[\nu]_g|x_{\min})}\langle F|_{[\mu]_g}\rangle_{W(p,[\lambda]_g)}\le\langle F\rangle_{W(p,[\lambda]_g)}\le\langle F|_{[\nu]_g}\rangle_{W(p,[\nu]_g|x_{\max})}\langle F|_{[\mu]_g}\rangle_{W(p,[\lambda]_g)};$$
--
--   if $F|_{[\nu]_g}$ is nonincreasing, both inequalities are reversed. Averages over $[\lambda]_g$ are unconstrained. Each upper bound (the right inequality in the nondecreasing case, the $x_{\min}$ inequality in the nonincreasing case) is asserted when the constrained Schur polynomial it uses, $s^{[\nu]_g|x_{\max}}(p)$ resp. $s^{[\nu]_g|x_{\min}}(p)$, is positive.
--
--   **Formalization Note** When that Schur polynomial vanishes, the convention (S282) sets the constrained average to $0$ and the printed upper bound fails: $d=2$, $p=(1,0)$, $[\lambda]_g$ two boxes in one row, $[\nu]_g$ the right box, $F\equiv F|_{[\nu]_g}\equiv F|_{[\mu]_g}\equiv1$ gives $x_{\max}=(2,2)$ on the right box, $s^{[\nu]_g|x_{\max}}(p)=p_2=0$, and the printed bound reads $1\le0$. The lower bounds hold without the condition.
--
--   Differences from the source:
--   - correction: the upper bounds of (S387) for every p ∈ ℝ^d_{≥0} → the upper bound for nondecreasing F|_ν assumes s^{[ν]_g|x_max}(p) > 0, the one for nonincreasing F|_ν assumes s^{[ν]_g|x_min}(p) > 0; reason: counterexample p = (1, 0), [λ]_g = two boxes in a row, [ν]_g = right box, F ≡ 1 (the printed bound reads 1 ≤ 0); the proof applies Theorem S5.13, which requires these Schur polynomials to be positive; the cases excluded are exactly those where the bound's right side is the 0 convention
--   - encoding: symbols 1, …, d and constraint bounds in {1, …, d} → symbols Fin d (0-based) and ℤ-valued bounds restricted to {0, …, d − 1}; reason: a relabelling
--   - encoding: the lowest and highest weight gWTs → any lw, hw with the defining extremality; reason: Definition S5.20
--   - encoding: unconstrained averages ⟨·⟩_{W(p,[λ]_g)} → averages with the trivial constraint (bounds 0 and d − 1); reason: Remark S5.7
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S5.25, p. 54 (PDF 70)

import Mathlib
import Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S5.25 (Splitting averages for gYDs with constraints), PDF 70. Let `[ν]_g ⊆ [λ]_g`,
`[µ]_g = [λ]_g ∖ [ν]_g`, `F = F|_ν · F|_µ` with all three nonnegative, and
`x_min = x({lw|_µ})`, `x_max = x({hw|_µ})`. If `F|_ν` is nondecreasing in every entry,
`⟨F⟩_{W(p,[λ]_g)} ≥ ⟨F|_ν⟩_{W(p,[ν]_g|x_min)} ⟨F|_µ⟩_{W(p,[λ]_g)}` and
`⟨F⟩_{W(p,[λ]_g)} ≤ ⟨F|_ν⟩_{W(p,[ν]_g|x_max)} ⟨F|_µ⟩_{W(p,[λ]_g)}` (Eq. (S387)); if `F|_ν` is
nonincreasing, both inequalities are reversed. (`p ≥ 0`.)
**Corrected:** each upper bound is stated when the constrained Schur polynomial it uses is
positive (`s^{[ν]_g|x_max}(p) > 0`, resp. `s^{[ν]_g|x_min}(p) > 0`). When it vanishes the paper's
convention (S282) makes that average `0` and the printed upper bound fails, e.g. `d = 2`,
`p = (1, 0)`, `[λ]_g` two boxes in a row, `[ν]_g` the right box, `F ≡ 1`: `⟨F⟩ = 1 > 0`. -/
theorem theorem_S5_25 {d : ℕ} (Λ ν : Finset Box) (hν : ν ⊆ Λ) (p : Fin d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (F : (Λ → Fin d) → ℝ) (Fν : (ν → Fin d) → ℝ)
    (Fμ : ((Λ \ ν : Finset Box) → Fin d) → ℝ) (hF0 : ∀ w, 0 ≤ F w) (hFν0 : ∀ w, 0 ≤ Fν w)
    (hFμ0 : ∀ w, 0 ≤ Fμ w)
    (hsplit : ∀ w, F w = Fν (restrictG hν w) * Fμ (restrictG Finset.sdiff_subset w))
    (lw hw : Λ → Fin d) (hlw : IsLowestGWT Λ lw) (hhw : IsHighestGWT Λ hw) :
    let xmin := inducedConstraint ν (restrictG Finset.sdiff_subset lw : (Λ \ ν : Finset Box) → Fin d)
    let xmax := inducedConstraint ν (restrictG Finset.sdiff_subset hw : (Λ \ ν : Finset Box) → Fin d)
    let avgμ := weylAvgG Λ (trivialConstraint d Λ) (fun w => Fμ (restrictG Finset.sdiff_subset w)) p
    let avg := weylAvgG Λ (trivialConstraint d Λ) F p
    (MonotoneFilling Fν →
        weylAvgG ν xmin Fν p * avgμ ≤ avg ∧
          (0 < genSchur ν xmax p → avg ≤ weylAvgG ν xmax Fν p * avgμ)) ∧
      (AntitoneFilling Fν →
        (0 < genSchur ν xmin p → avg ≤ weylAvgG ν xmin Fν p * avgμ) ∧
          weylAvgG ν xmax Fν p * avgμ ≤ avg) := by sorry

end GeneralQPA
