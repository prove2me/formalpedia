-- Prove2me | Theorems.hex_fe.hex_3b.Thm_GlobalTheory_SchurExt_unblk_blk
-- name    : GlobalTheory.SchurExt.unblk_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:30:48.6294+00:00
-- url     : https://prove2.me/theorems/fe3ba5c6-fa9f-58f2-aecf-2c925fa809d4
-- title:
--   Schur Ext: unblk blk
-- statement:
--   The Schur Ext construction uses the unblk blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIdempotentElemIdemSf.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsIdempotentElemIdemSf.lean#L90-L91

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_30.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicWhittakerEquivariantBumpMirabolic
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E]
variable {R : Type} [CommRing R] {m r : ℕ}

theorem GlobalTheory.SchurExt.unblk_blk (M : Matrix (Fin (m + r + 1 + 1)) (Fin (m + r + 1 + 1)) R) : unblk (blk M) = M := by sorry
