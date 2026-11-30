-- Prove2me | Theorems.hex_e9.hex_b8.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_SDM_aE_mul_neg__764c429675ec
-- name    : P2M_PositivityTheory_Rg_Sw_AbsSt_SDM_aE_mul_neg__764c429675ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:58:00.628538+00:00
-- url     : https://prove2.me/theorems/e9b8b9cd-998b-5764-8433-6e04c4258016
-- title:
--   P2 M Positivity Theory Rg Sw Abs St SDM a E mul neg  764c429675ec: P2 M Positivity Theory Rg Sw Abs St SDM a E mul neg  764c429675ec
-- statement:
--   The P2 M Positivity Theory Rg Sw Abs St SDM a E mul neg  764c429675ec construction uses the P2 M Positivity Theory Rg Sw Abs St SDM a E mul neg  764c429675ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerMA.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerMA.lean#L23-L25

import Mathlib
import Definitions.hex_86.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerMSt
import Definitions.hex_9e.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_WeightFactorDilation
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_a4.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerMA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.SDM
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_AbsSt_SDM_aE_mul_neg__764c429675ec (H : Matrix (Fin n) (Fin n) ℂ) (σ : ℝ) : aE H σ * aE H (-σ) = 1 := by sorry

alias «PositivityTheory».«Rg».«Sw».«AbsSt».«SDM».«aE_mul_neg'» := P2M_PositivityTheory_Rg_Sw_AbsSt_SDM_aE_mul_neg__764c429675ec
