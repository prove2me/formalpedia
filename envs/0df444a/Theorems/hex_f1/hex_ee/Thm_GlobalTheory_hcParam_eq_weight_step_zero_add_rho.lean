-- Prove2me | Theorems.hex_f1.hex_ee.Thm_GlobalTheory_hcParam_eq_weight_step_zero_add_rho
-- name    : GlobalTheory.hcParam_eq_weight_step_zero_add_rho
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:52:29.152444+00:00
-- url     : https://prove2.me/theorems/f1ee92e4-4036-5d69-ba82-a0b4d5975d85
-- title:
--   Global Theory: hc Param eq weight step zero add rho
-- statement:
--   The Global Theory construction uses the hc Param eq weight step zero add rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HcParamEqWeightStepZeroAddRho.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HcParamEqWeightStepZeroAddRho.lean#L9-L20

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcParamEqWeightStepZeroAddRho
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory

theorem GlobalTheory.hcParam_eq_weight_step_zero_add_rho : ∀ (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (i : Fin D.R.k), (((D.hcW u τ).u i : ℚ) : ℝ) = ((Formalism.L2.Forms.lamT u 0 τ).w (Fin.cast D.R.N_zero.symm i) : ℝ) + ((rhoVec D.R.k i : ℚ) : ℝ) := by sorry
