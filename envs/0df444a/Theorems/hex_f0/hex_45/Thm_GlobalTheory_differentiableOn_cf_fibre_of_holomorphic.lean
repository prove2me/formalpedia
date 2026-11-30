-- Prove2me | Theorems.hex_f0.hex_45.Thm_GlobalTheory_differentiableOn_cf_fibre_of_holomorphic
-- name    : GlobalTheory.differentiableOn_cf_fibre_of_holomorphic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:31.804233+00:00
-- url     : https://prove2.me/theorems/f04581d8-19da-536d-90e9-d5ba2276ece8
-- title:
--   Global Theory: differentiable On cf fibre of holomorphic
-- statement:
--   The Global Theory construction uses the differentiable On cf fibre of holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFourierCoeffFamily.lean#L10-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFourierCoeffFamily.lean#L10-L34

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_ee.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.differentiableOn_cf_fibre_of_holomorphic :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
      {U : Set E} (a : Pt E g → ℂ), IsOpen U → DifferentiableOn ℂ a (cov U g) →
      ∀ n : Fin g → ℤ, DifferentiableOn ℂ (fun b => cf (fun z => a (b, z)) n) U := by sorry
