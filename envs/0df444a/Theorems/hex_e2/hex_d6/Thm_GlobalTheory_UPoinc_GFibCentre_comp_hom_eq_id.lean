-- Prove2me | Theorems.hex_e2.hex_d6.Thm_GlobalTheory_UPoinc_GFibCentre_comp_hom_eq_id
-- name    : GlobalTheory.UPoinc.GFibCentre.comp_hom_eq_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:00:04.724122+00:00
-- url     : https://prove2.me/theorems/e2d63712-a22f-5fe8-af8e-382ba7c3766f
-- title:
--   GFib Centre: comp hom eq id
-- statement:
--   The GFib Centre construction uses the comp hom eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLatticeUnitaryClassicalTraitCentre.lean#L107-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterLatticeUnitaryClassicalTraitCentre.lean#L107-L120

import Mathlib
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsExt
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtIffOfSpecializes
import Definitions.hex_76.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernel
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_97.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusTorsionPointStandardAlternatingForm
import Definitions.hex_f8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelMapTorsionCharacters
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenMap
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_8a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabOntoAndKer
import Definitions.hex_78.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaPos
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_62.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuationSubring
import Definitions.hex_74.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AssociatedPsiCoordinatesOfTauUnits
import Definitions.hex_0a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreIsoSpecialisesToFieldPoints
import Definitions.hex_ba.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrFactorPointPadicAlgClosure
import Definitions.hex_6d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeOfUniformisationEqModelLattice
import Definitions.hex_2f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPullbackSemiAbelianDvr
import Definitions.hex_b1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelCongruenceEndoAllAlgClosedFields
import Definitions.hex_60.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormTauLineBundleCoordinateEqExpStatement
import Definitions.hex_45.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeUnitaryClassicalTraitCentre
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.FibLat
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory.Poinc.Eq8 GlobalTheory.TorusPart GlobalTheory.ZM GlobalTheory.SiegelTor
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.GFibCentre

theorem GlobalTheory.UPoinc.GFibCentre.comp_hom_eq_id {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {R : Subalgebra o Ω}
    (frac : ∀ x : Ω, ∃ a ∈ R, ∃ b ∈ R, x = a / b) {A : Over (Sp R)} [GrpObj A] {A₀ : Over (Sp Ω)} [GrpObj A₀]
    {α : A₀.left ⟶ A.left} (hα : IsGrpPullback A₀ A (spMap R.val.toRingHom) α) (b : baseOver (Sp R) ⟶ A)
    (w : Sp Ω ⟶ A₀.left) (hw : w ≫ α = spMap R.val.toRingHom ≫ b.left) : w ≫ A₀.hom = 𝟙 _ := by sorry
