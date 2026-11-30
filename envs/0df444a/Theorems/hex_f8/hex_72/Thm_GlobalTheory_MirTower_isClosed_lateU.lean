-- Prove2me | Theorems.hex_f8.hex_72.Thm_GlobalTheory_MirTower_isClosed_lateU
-- name    : GlobalTheory.MirTower.isClosed_lateU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:55:00.063461+00:00
-- url     : https://prove2.me/theorems/f87218d7-5472-5476-ab85-2f0876012155
-- title:
--   Mir Tower: is Closed late U
-- statement:
--   The Mir Tower construction uses the is Closed late U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L183-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEqColGenMulBlkU.lean#L183-L194

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.MirTower.isClosed_lateU [TopologicalSpace R] [T2Space R] (n : ℕ) : IsClosed (lateU R a n : Set (GL (Fin a) R)) := by sorry
