-- Prove2me | Theorems.hex_e1.hex_6c.Thm_GlobalTheory_InertConvMul_conv_of
-- name    : GlobalTheory.InertConvMul.conv_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:11:04.811281+00:00
-- url     : https://prove2.me/theorems/e16c98c8-8fd3-5301-8c1b-725368802bd9
-- title:
--   Inert Conv Mul: conv of
-- statement:
--   The Inert Conv Mul construction uses the conv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertHeckeOperatorConvolutionEqComp.lean#L46-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InertHeckeOperatorConvolutionEqComp.lean#L46-L211

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_af.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertSatakeParametersEqOfIso
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertLocalMemUnitaryGroupAntidiagonalFormStatement
import Definitions.hex_ba.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertLocalMemIntegralPointsOfLatticeStabilizerStatement
import Definitions.hex_5d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertLocalSurjectiveFromTrivOutsideStatement
import Definitions.hex_89.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeFunIAddSmulStatement
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertHeckeOperatorConvolutionEqComp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.UG
noncomputable section
open GlobalTheory.SatInd
open GlobalTheory GlobalTheory.InertConvMul
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {w : HeightOneSpectrum (𝓞 L)}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.InertConvMul.conv_of (Dv : InertDatum L n v w) (U : Subgroup (GAf L n))
    (hU : ∀ κ, TrivOutside {v} κ → (κ ∈ U ↔ κ ∈ Umax L n))
    (hA : ∀ x : GAf L n, Dv.loc x ∈ GU Dv.σw n)
    (hK : ∀ u ∈ Umax L n, (⟨Dv.loc u, hA u⟩ : GU Dv.σw n) ∈ KU Dv.σw n)
    (hC : ∀ y ∈ GU Dv.σw n, ∃ x : GAf L n, TrivOutside {v} x ∧ Dv.loc x = y)
    (W : Type) [AddCommGroup W] [Module ℂ W]
    (h : GU Dv.σw n → ℂ) (hh : h ∈ Hecke ℂ (KU Dv.σw n))
    (h' : GU Dv.σw n → ℂ) (hh' : h' ∈ Hecke ℂ (KU Dv.σw n))
    (f : GAf L n → W) (hf : ∀ κ ∈ U, NG.rt L n κ f = f) :
    heckeFunI L n U Dv (conv (KU Dv.σw n) h h') f =
      heckeFunI L n U Dv h (heckeFunI L n U Dv h' f) := by sorry
