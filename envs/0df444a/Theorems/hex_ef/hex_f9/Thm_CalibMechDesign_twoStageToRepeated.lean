-- Prove2me | Theorems.hex_ef.hex_f9.Thm_CalibMechDesign_twoStageToRepeated
-- name    : CalibMechDesign.twoStageToRepeated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:34:29.3448+00:00
-- url     : https://prove2.me/theorems/eff9b03d-06f0-5ed3-bddd-7d08c526fe91
-- title:
--   Every IC and IR two-stage outcome has a repeated implementation
-- statement:
--   With finite states, types and allocations and i.i.d. types independent of the persistent state, every outcome implemented by a Bayes-plausible experiment followed by incentive compatible and individually rational rules admits a repeated implementation:
--   $$\mathcal O_{\rm two\text{-}stage}^{\rm IC,IR}\subseteq \mathcal O_{\rm rep}.$$
--
--   The repeated mechanism has a finite independent device, a finite message space containing a null message, and a best response with convergent occupation measures.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.1, sufficiency of Theorem 3, pp. 48–49, equations (C.22)–(C.23).

import Theorems.hex_d4.hex_62.Thm_CalibMechDesign_realizeFiniteDisclosure
import Theorems.hex_54.hex_20.Thm_CalibMechDesign_repeatedOccupationFactor
import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Filter Topology

theorem CalibMechDesign.twoStageToRepeated {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (v : A → Θ → Ω → ℝ)
    (hv : TwoStageImplementableWith p (fun _ => f)
      (fun μ r => ICBelief u μ.val r ∧ IRBelief u a0 μ.val r) v) : RepImplementable p f u a0 v := by sorry
