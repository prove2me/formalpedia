-- Prove2me | Theorems.hex_dd.hex_33.Thm_GlobalTheory_FlagBundle_exists_flagCpt
-- name    : GlobalTheory.FlagBundle.exists_flagCpt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:58:44.277248+00:00
-- url     : https://prove2.me/theorems/dd338df9-d407-591a-804e-5e3ddb888b2e
-- title:
--   Flag Bundle: exists flag Cpt
-- statement:
--   The Flag Bundle construction uses the exists flag Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothOfAlgClosedUnif.lean#L112-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothOfAlgClosedUnif.lean#L112-L152

import Mathlib
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriIff
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjectiveBundleOfLatticeIsProjOverStatement
import Definitions.hex_33.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAffineSpaceCoveredMorphismStatement
import Definitions.hex_f9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModelStatement
import Definitions.hex_95.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineSpaceCoveredSmoothOfRelativeDimensionAddStatement
import Definitions.hex_82.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricallyIntegralStatement
import Definitions.hex_e8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreservesRadicalPrincipalIdealsOfAffineSpaceCoveStatement
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlockStatement
import Definitions.hex_cd.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedFrameFamilyLongerFlagGenericLineStatement
import Definitions.hex_6c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueProjectiveBundleFlagRefinementStatement
import Definitions.hex_d1.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagRefinementBundleCompStatement
import Definitions.hex_86.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyFlagRefinementBundleOfGoodModelStatement
import Definitions.hex_dd.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReducedCartierDivisorOfSncClosedStatement
import Definitions.hex_8a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReducedEffectiveCartierDivisorPullbackStatement
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLieEigenpartsFrameFamilyOverVarietyStatement
import Definitions.hex_58.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TautologicalFamilyRefinementCompatibleLieAlgebraStatement
import Definitions.hex_ac.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGradedLineDivisorsFullFlagStatement
import Definitions.hex_ab.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedPointOverOfLieEigenspaceFrameStatement
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenFrameBasePointLiftsUniqueFlagSpaceStatement
import Definitions.hex_1a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietiesComponentsSmoothGenericFibreStatement
import Definitions.hex_7e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceDimensionEqSumChooseStatement
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
open Limits NumberField Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Z : Model Xo c β)
  {F : Type} [Field F] (e : F ≃+* c.F)

theorem GlobalTheory.FlagBundle.exists_flagCpt (hS : ReciprocityTheory.AnForm.R.FinalTheorems.Snc (genBdIdeal Z)) (B : GlobalTheory.ProjVar.Var F) (j : B.X ⟶ gen Z)
    [IsOpenImmersion j] (hj : j ≫ genStr Z ≫ spMap e.toRingHom = B.str) :
    ∃ (C : FlagCpt Z e) (f : C.Y.X ⟶ B.X), C.π = f ≫ j ∧ C.Y.dim = B.dim + ∑ τ : E →+* ℂ, (Dw.mult τ).choose 2 ∧
      ∀ (K : Type) [Field K] (χ : c.F →+* K) (x : Sp K ⟶ gen Z) (x' : Sp K ⟶ B.X), x' ≫ j = x →
        x ≫ genStr Z = spMap χ → ∀ g : EigFrame Z χ (x ≫ genι Z), ∃! p : Sp K ⟶ C.Y.X, p ≫ f = x' ∧ C.Carries p g := by sorry
