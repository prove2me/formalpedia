-- Prove2me | Theorems.hex_e0.hex_7b.Thm_GlobalTheory_EtC_FiniteTypeApprox_map_id_apply
-- name    : GlobalTheory.EtC.FiniteTypeApprox.map_id_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:37:44.3186+00:00
-- url     : https://prove2.me/theorems/e07bc7c6-7607-55c1-b7f5-41f61ee070fd
-- title:
--   Finite Type Approx: map id apply
-- statement:
--   The Finite Type Approx construction uses the map id apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyInjectiveOfIsoOnFiniteTypeRings.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyInjectiveOfIsoOnFiniteTypeRings.lean#L24-L26

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexCohomologyCommutesWithFilteredColimitsStatement
import Definitions.hex_6c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicPropertiesStatement
import Definitions.hex_cd.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreservesFilteredColimitsAddCommGrpIffElementsStatement
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitFiniteTypeIntRings
import Definitions.hex_57.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyInjectiveOfIsoOnFiniteTypeRings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FiniteTypeApprox

theorem GlobalTheory.EtC.FiniteTypeApprox.map_id_apply (N : CommRingCat.{0} ⥤ AbCx) (A : CommRingCat.{0}) (n : ℤ) (x : (N.obj A).X n) :
    (N.map (𝟙 A)).f n x = x := by sorry
