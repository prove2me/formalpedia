-- Prove2me | Theorems.hex_ee.hex_4b.Thm_GlobalTheory_HeckeScalarAll_finsum_cosets_eq
-- name    : GlobalTheory.HeckeScalarAll.finsum_cosets_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:59:19.679859+00:00
-- url     : https://prove2.me/theorems/ee4bd134-4df3-5034-aa24-cfb776edd146
-- title:
--   Hecke Scalar All: finsum cosets eq
-- statement:
--   The Hecke Scalar All construction uses the finsum cosets eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalHeckeScalarOnTypeSpacesAllPlaces.lean#L43-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalHeckeScalarOnTypeSpacesAllPlaces.lean#L43-L95

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_ce.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevelStatement
import Definitions.hex_0e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSphericalStatement
import Definitions.hex_b0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalHeckeScalarOnTypeSpacesAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.HeckeScalarAll
open Classical

theorem GlobalTheory.HeckeScalarAll.finsum_cosets_eq {G W : Type} [Group G] [AddCommGroup W] (J U : Subgroup G) (Dset : Set G) (F : G → W)
    (hJU : ∀ x ∈ Dset, ∀ x' ∈ Dset, (x⁻¹ * x' ∈ J ↔ x⁻¹ * x' ∈ U))
    (hF : ∀ x ∈ Dset, ∀ x' ∈ Dset, x⁻¹ * x' ∈ U → F x = F x') :
    (∑ᶠ c : G ⧸ J, if hc : ∃ x ∈ Dset, (x : G ⧸ J) = c then F hc.choose else 0) =
    ∑ᶠ c : G ⧸ U, if hc : ∃ x ∈ Dset, (x : G ⧸ U) = c then F hc.choose else 0 := by sorry
