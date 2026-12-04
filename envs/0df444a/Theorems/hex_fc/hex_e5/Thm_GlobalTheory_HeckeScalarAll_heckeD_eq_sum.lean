-- Prove2me | Theorems.hex_fc.hex_e5.Thm_GlobalTheory_HeckeScalarAll_heckeD_eq_sum
-- name    : GlobalTheory.HeckeScalarAll.heckeD_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:58:45.575289+00:00
-- url     : https://prove2.me/theorems/fce5bb1c-6a36-5161-a51f-7bb334438aab
-- title:
--   Hecke Scalar All: hecke D eq sum
-- statement:
--   The Hecke Scalar All construction uses the hecke D eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalHeckeScalarOnTypeSpacesAllPlaces.lean#L107-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SphericalHeckeScalarOnTypeSpacesAllPlaces.lean#L107-L126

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
import Theorems.hex_64.hex_77.Thm_GlobalTheory_HeckeScalarSph_heckeD_eq_sum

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
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
open Classical

theorem GlobalTheory.HeckeScalarAll.heckeD_eq_sum (J : Subgroup (GAf L n)) (Dset : Set (GAf L n))
    (hfin : ((fun x : GAf L n => (x : GAf L n ⧸ J)) '' Dset).Finite) (f : GAf L n → W) :
    NG.heckeD J Dset f = ∑ c ∈ hfin.toFinset,
      (if hc : ∃ x ∈ Dset, (x : GAf L n ⧸ J) = c then NG.rt L n hc.choose f else 0) := by sorry
