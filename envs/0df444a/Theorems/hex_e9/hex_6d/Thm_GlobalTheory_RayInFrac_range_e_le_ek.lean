-- Prove2me | Theorems.hex_e9.hex_6d.Thm_GlobalTheory_RayInFrac_range_e_le_ek
-- name    : GlobalTheory.RayInFrac.range_e_le_ek
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T21:07:55.346022+00:00
-- url     : https://prove2.me/theorems/e96da5ef-ded8-5d1a-9752-f3a34c8254ef
-- title:
--   Ray In Frac: range e le ek
-- statement:
--   The Ray In Frac construction uses the range e le ek property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallCoeffFieldEmbeddingCompHostMap.lean#L216-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallCoeffFieldEmbeddingCompHostMap.lean#L216-L226

import Mathlib
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RangeLeRangeOfIsUnramifiedAt
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_f7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsApplyEqOfNormal
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_a0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RayClassFieldInfModulusEqSupStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedAtOfIsUnramifiedInGaloisExtensionStatement
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootInRayClassFieldNatModulusStatement
import Definitions.hex_d8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaloisRatComplexImageRayClassFieldStatement
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOneStatement
import Definitions.hex_d4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallCoeffFieldEmbeddingCompHostMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.SeriesTie GlobalTheory.FieldSize
open Formalism.L2.Host (embLL0)
open GlobalTheory GlobalTheory.RayInFrac

theorem GlobalTheory.RayInFrac.range_e_le_ek (D : D7) (ρ : Setup D.ntw) (hρ : ρ.Good) (i : D.ntw.Tw) (b : Bool) (k : ℕ) :
    (ρ.e i b).fieldRange ≤ (ρ.ek i b k).fieldRange := by sorry
