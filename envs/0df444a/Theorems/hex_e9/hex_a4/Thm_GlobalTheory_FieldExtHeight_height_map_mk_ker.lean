-- Prove2me | Theorems.hex_e9.hex_a4.Thm_GlobalTheory_FieldExtHeight_height_map_mk_ker
-- name    : GlobalTheory.FieldExtHeight.height_map_mk_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:32:56.487214+00:00
-- url     : https://prove2.me/theorems/e9a47725-aea0-47cf-891b-af95185234e1
-- title:
--   Field Ext Height: height map mk ker
-- statement:
--   The Field Ext Height construction uses the height map mk ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightEqOfMemMinimalPrimesMap.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightEqOfMemMinimalPrimesMap.lean#L39-L47

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMaximalLePrimeAddDim
import Definitions.hex_08.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightEqOfMemMinimalPrimesMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldExtHeight
open ReciprocityTheory.CA TensorProduct

theorem GlobalTheory.FieldExtHeight.height_map_mk_ker {R A : Type*} [CommRing R] [CommRing A] (π : R →+* A)
    (hπ : Function.Surjective π) (q : Ideal A) :
    ((q.comap π).map (Ideal.Quotient.mk (RingHom.ker π))).height = q.height := by sorry
