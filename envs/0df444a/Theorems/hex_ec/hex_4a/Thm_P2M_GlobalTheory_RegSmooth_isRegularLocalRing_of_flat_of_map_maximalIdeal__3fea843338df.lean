-- Prove2me | Theorems.hex_ec.hex_4a.Thm_P2M_GlobalTheory_RegSmooth_isRegularLocalRing_of_flat_of_map_maximalIdeal__3fea843338df
-- name    : P2M_GlobalTheory_RegSmooth_isRegularLocalRing_of_flat_of_map_maximalIdeal__3fea843338df
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:47:55.347058+00:00
-- url     : https://prove2.me/theorems/ec4af78a-6cfd-56a9-a4c0-29ba374d5b56
-- title:
--   P2 M Global Theory Reg Smooth is Regular Local Ring of flat of map maximal Ideal  3fea843338df: P2 M Global Theory Reg Smooth is Regular Local Ring of flat of map maximal Ideal  3fea843338df
-- statement:
--   The P2 M Global Theory Reg Smooth is Regular Local Ring of flat of map maximal Ideal  3fea843338df construction uses the P2 M Global Theory Reg Smooth is Regular Local Ring of flat of map maximal Ideal  3fea843338df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimensionOfIsEtaleCompletion.lean#L83-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimensionOfIsEtaleCompletion.lean#L83-L94

import Mathlib
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIsEtaleCompletion
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSmooth

theorem P2M_GlobalTheory_RegSmooth_isRegularLocalRing_of_flat_of_map_maximalIdeal__3fea843338df {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsRegularLocalRing B] (φ : A →+* B) (hf : φ.Flat)
    (h : (maximalIdeal A).map φ = maximalIdeal B) :
    IsRegularLocalRing A ∧ ringKrullDim A = ringKrullDim B := by sorry

alias «GlobalTheory».«RegSmooth».«isRegularLocalRing_of_flat_of_map_maximalIdeal'» := P2M_GlobalTheory_RegSmooth_isRegularLocalRing_of_flat_of_map_maximalIdeal__3fea843338df
