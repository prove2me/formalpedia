-- Prove2me | Theorems.hex_dd.hex_1d.Thm_CalibMechDesign_finiteTwoStageMoments
-- name    : CalibMechDesign.finiteTwoStageMoments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:15:43.311492+00:00
-- url     : https://prove2.me/theorems/dd1dccbb-ce78-5e1a-91a1-aaf7d7cee723
-- title:
--   Finite belief and allocation pairs preserve the joint outcome
-- statement:
--   Suppose a two-stage experiment implements $v$ with prior $p$, conditional type law $f$, and a closed feasibility condition on pairs of beliefs and allocation rules. There are finitely many feasible pairs $(\mu_j,r_j)$ and probability weights $w_j$ such that
--   $$\sum_j w_j\mu_j(\omega)=p(\omega),\qquad v(a,t,\omega)=f(t\mid\omega)\sum_j w_j\mu_j(\omega)r_j(a\mid t).$$
--
--   The same finite representation preserves every coordinate of the prior and of the joint outcome simultaneously.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.1 after (C.22), p. 48, and Appendix C.2.2, Step 2, p. 60. Closed-feasible-set formulation of the finite-support reduction.

import Theorems.hex_dd.hex_1e.Thm_IsCompact_convexHull
import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static
open MeasureTheory CalibMechDesign Finset Set
open scoped ENNReal

theorem CalibMechDesign.finiteTwoStageMoments {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Ω → Θ → ℝ)
    (C : Belief Ω → (Θ → A → ℝ) → Prop)
    (hC : IsClosed {z : Belief Ω × (Θ → Belief A) | C z.1 (fun t => (z.2 t).val)})
    (v : A → Θ → Ω → ℝ) (hv : TwoStageImplementableWith p f C v) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (m : Fin n → Belief Ω) (r : Fin n → Θ → Belief A),
      w ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, C (m j) (fun t => (r j t).val)) ∧
      (∀ ω, ∑ j, w j * (m j).val ω = p ω) ∧
      ∀ a t ω, v a t ω = f ω t * ∑ j, w j * ((m j).val ω * (r j t).val a) := by sorry
