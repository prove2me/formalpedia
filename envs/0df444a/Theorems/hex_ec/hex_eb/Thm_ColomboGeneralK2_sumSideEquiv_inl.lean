-- Prove2me | Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
-- name    : ColomboGeneralK2.sumSideEquiv_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:24:28.81713+00:00
-- url     : https://prove2.me/theorems/ecebf66f-024f-51ca-9975-6d8eb955ed6c
-- title:
--   Colombo General K2: sum Side Equiv inl
-- statement:
--   The Colombo General K2 construction uses the sum Side Equiv inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L45-L47
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddDeBruijnShuffle.lean#L45-L47

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.sumSideEquiv_inl (m : Nat) (q : Fin m) :
    sumSideEquiv m (Sum.inl q) = (q, 0) := by sorry

attribute [defeq] ColomboGeneralK2.sumSideEquiv_inl
