-- Prove2me | Theorems.hex_e8.hex_d0.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_natDegree_rows_le
-- name    : GlobalTheory.HeckeFamilyMatrices.SlPAct.natDegree_rows_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:03:19.306778+00:00
-- url     : https://prove2.me/theorems/e8d0537e-ea7d-593e-ad24-aa1530d5648a
-- title:
--   Sl PAct: nat Degree rows le
-- statement:
--   The Sl PAct construction uses the nat Degree rows le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PolyDegreeSlashActionRightActionProperties.lean#L40-L47

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SlPAct

theorem GlobalTheory.HeckeFamilyMatrices.SlPAct.natDegree_rows_le (g : Matrix (Fin 2) (Fin 2) ℤ) {i w : ℕ} (hi : i ≤ w) :
    (rowA g ^ i * rowB g ^ (w - i)).natDegree ≤ w := by sorry
