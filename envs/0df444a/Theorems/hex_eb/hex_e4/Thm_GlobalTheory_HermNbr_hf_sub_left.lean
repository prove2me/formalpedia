-- Prove2me | Theorems.hex_eb.hex_e4.Thm_GlobalTheory_HermNbr_hf_sub_left
-- name    : GlobalTheory.HermNbr.hf_sub_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:40.482992+00:00
-- url     : https://prove2.me/theorems/ebe446e6-300e-5161-adb2-bbd71af0f310
-- title:
--   Herm Nbr: hf sub left
-- statement:
--   The Herm Nbr construction uses the hf sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HfAlgSmulRight.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HfAlgSmulRight.lean#L69-L74

import Mathlib
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
open scoped BigOperators
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}

theorem GlobalTheory.HermNbr.hf_sub_left (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K)
    (x y z : Fin r → K) :
    _root_.GlobalTheory.HermNbr.hf cK J (x - y) z =
      _root_.GlobalTheory.HermNbr.hf cK J x z - _root_.GlobalTheory.HermNbr.hf cK J y z := by sorry
