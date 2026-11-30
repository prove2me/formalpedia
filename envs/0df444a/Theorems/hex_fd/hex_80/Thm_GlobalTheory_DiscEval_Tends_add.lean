-- Prove2me | Theorems.hex_fd.hex_80.Thm_GlobalTheory_DiscEval_Tends_add
-- name    : GlobalTheory.DiscEval.Tends.add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:16.251371+00:00
-- url     : https://prove2.me/theorems/fd809317-0625-572a-98a3-a9d93dbd3c4d
-- title:
--   Tends: add
-- statement:
--   The Tends construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L51-L58

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}

theorem GlobalTheory.DiscEval.Tends.add {s t : ℕ → B} {y w : B} (h : Tends p i s y) (h' : Tends p i t w) :
    Tends p i (fun n => s n + t n) (y + w) := by sorry
