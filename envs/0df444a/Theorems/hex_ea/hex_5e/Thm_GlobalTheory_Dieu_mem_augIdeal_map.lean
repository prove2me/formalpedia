-- Prove2me | Theorems.hex_ea.hex_5e.Thm_GlobalTheory_Dieu_mem_augIdeal_map
-- name    : GlobalTheory.Dieu.mem_augIdeal_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:21:55.025641+00:00
-- url     : https://prove2.me/theorems/ea5eb4f0-f609-5da2-93a3-a7699fbd38fe
-- title:
--   Dieu: mem aug Ideal map
-- statement:
--   The Dieu construction uses the mem aug Ideal map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIsConnOfIsogeny.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupIsConnOfIsogeny.lean#L14-L18

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_33.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsConnOfIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu

theorem GlobalTheory.Dieu.mem_augIdeal_map {k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Bialgebra k A]
    [Bialgebra k B] (f : A →ₐc[k] B) {a : A} (ha : a ∈ augIdeal k A) : f a ∈ augIdeal k B := by sorry
