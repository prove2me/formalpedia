-- Prove2me | Theorems.hex_eb.hex_02.Thm_GlobalTheory_DiscEval_coeff_pow_of_lt
-- name    : GlobalTheory.DiscEval.coeff_pow_of_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:53:45.159631+00:00
-- url     : https://prove2.me/theorems/eb025c59-8ede-4134-b141-bd5818a53638
-- title:
--   Disc Eval: coeff pow of lt
-- statement:
--   The Disc Eval construction uses the coeff pow of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L188-L191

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

theorem GlobalTheory.DiscEval.coeff_pow_of_lt {u : PowerSeries K} (hu : constantCoeff u = 0) {m k : ℕ} (h : k < m) :
    coeff k (u ^ m) = 0 := by sorry
