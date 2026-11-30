-- Prove2me | Theorems.hex_e6.hex_d3.Thm_GlobalTheory_Hk_lev_finiteIndex
-- name    : GlobalTheory.Hk.lev_finiteIndex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:57.525156+00:00
-- url     : https://prove2.me/theorems/e6d3d870-305d-596e-8d64-e23ab28901e1
-- title:
--   Hk: lev finite Index
-- statement:
--   The Hk construction uses the lev finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevFiniteIndex.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevFiniteIndex.lean#L7-L12

import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.lev_finiteIndex : ∀ (N l : ℕ), 0 < N → 0 < l → (GlobalTheory.Hk.lev N l).FiniteIndex := by sorry
