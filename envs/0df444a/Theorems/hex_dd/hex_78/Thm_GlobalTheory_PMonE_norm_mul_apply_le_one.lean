-- Prove2me | Theorems.hex_dd.hex_78.Thm_GlobalTheory_PMonE_norm_mul_apply_le_one
-- name    : GlobalTheory.PMonE.norm_mul_apply_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T18:40:18.5528+00:00
-- url     : https://prove2.me/theorems/dd78a8f8-ad6d-400d-8ae8-8c8258462fa1
-- title:
--   PMon E: norm mul apply le one
-- statement:
--   The PMon E construction uses the norm mul apply le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalOfInvMul.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormalOfInvMul.lean#L38-L44

import Mathlib
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_94.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowTEqRowS
import Definitions.hex_8e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalOfInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMonE
open GlobalTheory GlobalTheory.PMonE
open Finset

theorem GlobalTheory.PMonE.norm_mul_apply_le_one {F : Type} [NormedField F] [IsUltrametricDist F] {m : Type} [Fintype m]
    (A B : Matrix m m F) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (i j : m) :
    ‖(A * B) i j‖ ≤ 1 := by sorry
