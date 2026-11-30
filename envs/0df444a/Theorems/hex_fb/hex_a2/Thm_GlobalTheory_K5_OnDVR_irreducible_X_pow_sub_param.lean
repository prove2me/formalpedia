-- Prove2me | Theorems.hex_fb.hex_a2.Thm_GlobalTheory_K5_OnDVR_irreducible_X_pow_sub_param
-- name    : GlobalTheory.K5.OnDVR.irreducible_X_pow_sub_param
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:43:55.592932+00:00
-- url     : https://prove2.me/theorems/fba2a302-b85e-448a-9b16-89727a6c0645
-- title:
--   On DVR: irreducible X pow sub param
-- statement:
--   The On DVR construction uses the irreducible X pow sub param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L71-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L71-L96

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5

theorem GlobalTheory.K5.OnDVR.irreducible_X_pow_sub_param (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    Irreducible (X ^ N - C (HahnSeries.single (1 : ℤ) (1 : K)) : Polynomial (LaurentSeries K)) := by sorry
