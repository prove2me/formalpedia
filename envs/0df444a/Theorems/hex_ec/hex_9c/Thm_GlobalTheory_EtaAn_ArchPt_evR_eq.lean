-- Prove2me | Theorems.hex_ec.hex_9c.Thm_GlobalTheory_EtaAn_ArchPt_evR_eq
-- name    : GlobalTheory.EtaAn.ArchPt.evR_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:44:19.214718+00:00
-- url     : https://prove2.me/theorems/ec9c6ba0-5d67-5649-a828-3d73f4a9c34b
-- title:
--   Arch Pt: ev R eq
-- statement:
--   The Arch Pt construction uses the ev R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/NormEtaProductFormLeAtUnitFrame.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/NormEtaProductFormLeAtUnitFrame.lean#L55-L66

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyUnifWitnessDataOfIsUnf
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_07.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLevGrpAndSpan
import Definitions.hex_fd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaNullValueExistsUniqueNaturalLinear
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_c3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EtaValAtExistsUniqueNatural
import Definitions.hex_e6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaProductRuleValueEqProductFormOfTestRingStatement
import Definitions.hex_34.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormNullValEqNormThetaStatement
import Definitions.hex_1e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AhFrameFactorEqNegOnePowRiemannFormStatement
import Definitions.hex_de.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitianStatement
import Definitions.hex_33.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactorStatement
import Definitions.hex_11.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2NormStatement
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FullLinearLevelEqExpPeriodsComplexPointStatement
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_RelabellingGoodEmbeddingIsTypeFnStatement
import Definitions.hex_4d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PeriodTorusIsTorusAtFrameStatement
import Definitions.hex_bd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormProdSumThetaLeExpTorusStatement
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormEtaProductFormLeAtUnitFrame
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaAn GlobalTheory.EtaAn.ArchPt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.EtaAn.ArchPt.evR_eq {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} (hA : AllTest Xo c)
    {R : ℕ} (hR : Odd R) {J : Type} [Fintype J] {n : ℕ} {cf : J → ℤ} {xs : J → Fin n → LatMod Dw (R ^ 4)}
    {f : Rul Xo c} (hf : IsEtaRule Xo c R cf xs f) (y : FrPt Xo c (CAt σ))
    (ev : LatMod Dw (R ^ 4) → (ptO Xo y.x ⟶ Xo.univ.t.G)) (w : LatMod Dw (R ^ 4) → CAt σ)
    (hev : IsFullLev Xo (R ^ 4) y.x ev) (hw : ∀ q, IsNullVal Xo c (R ^ 2) y (ev q) (w q)) :
    evR Xo c f y = etaExpr (R ^ 4) cf xs w := by sorry
