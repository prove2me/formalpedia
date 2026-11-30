-- Prove2me | Theorems.hex_e7.hex_f3.Thm_GlobalTheory_CsaCharpoly_injective_of_isSimpleRing
-- name    : GlobalTheory.CsaCharpoly.injective_of_isSimpleRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:30.642823+00:00
-- url     : https://prove2.me/theorems/e7f3b289-1935-553c-b60e-6127feee9320
-- title:
--   Csa Charpoly: injective of is Simple Ring
-- statement:
--   The Csa Charpoly construction uses the injective of is Simple Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyAlgHomEqMapMinpoly.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyAlgHomEqMapMinpoly.lean#L8-L19

import Mathlib
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CsaCharpoly
open Polynomial

theorem GlobalTheory.CsaCharpoly.injective_of_isSimpleRing {R S : Type} [Ring R] [IsSimpleRing R] [Ring S] [Nontrivial S]
    (f : R →+* S) : Function.Injective f := by sorry
