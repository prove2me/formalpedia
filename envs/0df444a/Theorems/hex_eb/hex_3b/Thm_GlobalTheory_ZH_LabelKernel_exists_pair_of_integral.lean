-- Prove2me | Theorems.hex_eb.hex_3b.Thm_GlobalTheory_ZH_LabelKernel_exists_pair_of_integral
-- name    : GlobalTheory.ZH.LabelKernel.exists_pair_of_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:22.134609+00:00
-- url     : https://prove2.me/theorems/eb3bef12-20a6-5370-827e-d9d6fee39cbd
-- title:
--   Label Kernel: exists pair of integral
-- statement:
--   The Label Kernel construction uses the exists pair of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LabelMapKernelEqIntegralTorsion.lean#L195-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LabelMapKernelEqIntegralTorsion.lean#L195-L212

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FurtherLawsOfLaws
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_79.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LabelMapKernelEqIntegralTorsion
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LabelKernel
open GlobalTheory.TorsionIntegral
open GlobalTheory.FormalPoint GlobalTheory.TorusExt
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {I : Ideal V} {D : DegData V I}
  {A : PolAV (Sp (FractionRing V))} {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G]
variable (hR : AdmBase V I) (hI : I ≠ ⊤) (U : Unif I D A G) {F : Type} [Field F] [Algebra (FractionRing V) F]
  {k : ℕ} (hk : 1 ≤ k)
include hR hI hk

theorem GlobalTheory.ZH.LabelKernel.exists_pair_of_integral (hL : Laws) (X : 𝟙_ (Over (Sp V)) ⟶ G) (x : TFK (R := V) F ⟶ A.A) (hx : x ^ k = 1)
    (h : x.left ≫ U.gen.inv.left ≫ pullback.fst G.hom (jK V) = (toUnit (TF (R := V) F) ≫ X).left) :
    ∃ p : QkPt D.toPre F k, p.y = 0 ∧ QkToAkU U.toUnifPre F k p x := by sorry
