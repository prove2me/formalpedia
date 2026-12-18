-- Prove2me | Theorems.hex_f1.hex_03.Thm_CalibMechDesign_finiteDynamicSplit
-- name    : CalibMechDesign.finiteDynamicSplit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:44:42.721279+00:00
-- url     : https://prove2.me/theorems/f1037340-7210-5219-86c6-61e6327a6d23
-- title:
--   Finite posterior splits for ex ante IR rules without profitable undetectable deviations
-- statement:
--   A two-stage outcome with ex ante individually rational rules and no profitable undetectable deviations admits a finite posterior split with precisely these constraints. In particular, for some weights $w_j$, posterior beliefs $\mu_j$ and rules $r_j$,
--   $$\sum_j w_j\mu_j=p,\qquad v(a,t,\omega)=f(t)\sum_j w_j\mu_j(\omega)r_j(a\mid t).$$
--
--   Conversely every such finite split gives a two-stage implementation, even if several labels have the same belief.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Step 2, following equation (C.39), pp. 56, 59–60.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
import Theorems.hex_dd.hex_1d.Thm_CalibMechDesign_finiteTwoStageMoments
import Theorems.hex_3c.hex_28.Thm_CalibMechDesign_poolFiniteBeliefs
open CalibMechDesign Finset

theorem CalibMechDesign.finiteDynamicSplit {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ) :
    TwoStageImplementableWith p (fun _ => f)
      (fun μ r => LacksPUD f (payoffAt u μ.val) r ∧ ExAnteIR f (payoffAt u μ.val) a0 r) v ↔
      ∃ (n : ℕ) (w : Fin n → ℝ) (μ : Fin n → Belief Ω) (r : Fin n → Θ → Belief A),
        w ∈ stdSimplex ℝ (Fin n) ∧
        (∀ j, LacksPUD f (payoffAt u (μ j).val) (fun t => (r j t).val) ∧
          ExAnteIR f (payoffAt u (μ j).val) a0 (fun t => (r j t).val)) ∧
        (∀ ω, ∑ j, w j * (μ j).val ω = p ω) ∧
        ∀ a t ω, v a t ω = f t * ∑ j, w j * ((μ j).val ω * (r j t).val a) := by sorry
