-- Prove2me | Theorems.hex_f4.hex_c1.Thm_GlobalTheory_CuspGeneric_blkU_eq_unip
-- name    : GlobalTheory.CuspGeneric.blkU_eq_unip
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:36.351885+00:00
-- url     : https://prove2.me/theorems/f4c1fa49-51df-5bad-92e7-62e9cec604cc
-- title:
--   Cusp Generic: blk U eq unip
-- statement:
--   The Cusp Generic construction uses the blk U eq unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalBlockAverageLastColumnEqZero.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalBlockAverageLastColumnEqZero.lean#L37-L49

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_d6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalBlockAverageLastColumnEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep MeasureTheory
open GlobalTheory GlobalTheory.CuspGeneric

theorem GlobalTheory.CuspGeneric.blkU_eq_unip {R : Type} [CommRing R] {a r : ℕ} (x : UnipotentBlockColumnIndex a r (a - 1) → R) :
    (blkU x : GL (Fin a) R) = unip (fun p => x (cuspBlockIndexEquivLastColumnIndex a r p)) := by sorry
