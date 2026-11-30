-- Prove2me | Theorems.hex_ec.hex_d1.Thm_Formalism_MainNotions_S0_family_statements_all
-- name    : Formalism.MainNotions.S0.family_statements_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:41:51.349129+00:00
-- url     : https://prove2.me/theorems/ecd12b3f-a60c-5577-ab62-37d7d2167592
-- title:
--   S0: family statements all
-- statement:
--   The S0 construction uses the family statements all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ThresholdCubicInequalitySignPattern.lean#L1564-L1631
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ThresholdCubicInequalitySignPattern.lean#L1564-L1631

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.S0.family_statements_all (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Gv : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Cnt.GaugeVol (Fm.D x i))
    (Cw : ℝ)
    (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' Cw)
    (Zl : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocalSplitGroups.TermLocs (Fm.D x i) (At x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ) (Vm : ∀ k r, ValMap k r)
    (g : UniformConstantsAndStatements.Given) (ca : AdmissibleBoundsFromSource.AdmC) (a : UniformConstantsAndStatements.AdmC) (Ca Cq C3 C3' C4 settingGapConstant Ch Cβ Cs Cq0 Cr C2 : ℝ) (x₀ : ℝ) (i₀ : Fm.Ix x₀)

    (hGiv : LocalBesselAndTopKernel.GivOk g.C0 g.Cg g.cb g.Cu g.cT g.CT) (hca : ca.Ok g.Cg) (hGam : max ca.CE ca.CN + 1 ≤ Fm.CGam)
    (hCl : 2 < sCl Fm) (hC' : 1 ≤ sC' Fm) (hC1 : 0 ≤ ca.C1) (h48C : settingGapConstant ≤ sCl Fm)
    (hCh : 0 ≤ Ch) (hβ : 1 ≤ Cβ) (hq0 : 0 < Cq0) (hr : 0 < Cr)

    (s71a : ∀ Cg cb Cu cT CT C0 : ℝ, FrobeniusProjectedBounds.FamilyGlobalDerivation Fm At Cg cb Cu cT CT C0)
    (s71b : FrobeniusProjectedBounds.SecondPartFamily Fm At g.Cg g.cb g.Cu g.cT g.CT g.C0 ca.cL ca.cN ca.CN ca.CE)
    (s27a : LocalBesselAndTopKernel.PeriodFamilyStatement Fm At Cw Y Zl cN Vm g.C0 g.Cg g.cb g.Cu g.cT g.CT Ca Cq ca.CA ca.CA' ca.Ce)
    (s27b : LocalBesselAndTopKernel.DeterminantValueFamily Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT C3 ca.C1 ca.C2 C3' C4 ca.c5 ca.CA ca.ep0 ca.CV)
    (s29n : NonGenericAndKTwoTheorems.FamilyNonGenericLocalBound Fm a.CNG) (s29k : NonGenericAndKTwoTheorems.FamilyNonIdentityTermSummabilityOfAdmissible Fm At Gv)
    (familyGenericCountBound : UniformConstantsAndStatements.PeriodFamilyStatement Fm g a ca.cN ca.CN) (familyNongenericCountBound : UniformConstantsAndStatements.DeterminantValueFamily Fm g a ca.CE)
    (s76 : AdmissibleBoundsFromSource.PeriodFamilyStatement Fm ⟨g.C0, g.Cg, g.cb, g.Cu, g.cT, g.CT⟩ ca) (s48 : CayleySignature.DeterminantValueFamily Fm settingGapConstant)

    (h07 : RadialChainStatements.OrbitValuationBound Fm ca.CA ca.CA' 5 Vm) (h26 : ThinScalesBound.FamilyThinScalesBound Fm Cq) (h26b : JointEigenvalueBoundsFromAnyDatum.OrbitValuationBound Fm Zl cN)
    (h30 : PlaceDegreeData.FamilyDiscreteSeriesDecay Fm)
    (h28 : AuxiliaryNormPrimes.OrbitValuationBound Fm ca.cL) (h28' : AuxiliaryNormPrimes.OrbitValuationBound Fm a.cL)
    (h28b1 : ∀ Cg cb Cu cT CT C0 : ℝ, VanishingOnXAndXPlusMass.Conclusion1Family Fm Cg cb Cu cT CT C0 1)
    (h28b2 : VanishingOnXAndXPlusMass.Conclusion2Family Fm) (h28b3 : VanishingOnXAndXPlusMass.Conclusion3Family Fm)
    (hB1 : ∀ x (i : Fm.Ix x), OnePlaceEstimates.RotatedSumBound (Fm.D x i) a.Ch a.Cg a.Cb) (hB2 : ∀ x (i : Fm.Ix x), OnePlaceEstimates.PathWeightComponents (Fm.D x i) a.secondBesselConstant)
    (hB3 : ∀ x (i : Fm.Ix x), OnePlaceEstimates.ConclusionB3 (Fm.D x i) a.Aw a.Ch a.Cgw a.Cbw)
    (h93 : OnePlaceEstimates.FamilySubmultiplicativeNorm Fm Ch Cs Cq0 Cr C2)

    (pExp : PX.ExpF Fm) (pId : PX.IdCellF Fm) (p2a : PX.TwoAF Fm) (p2ag : PX.TwoAgF Fm) (familyVolumeLowerBound : PX.FamilyVanishingCondition Fm)
    (pG : PX.GDrF Fm At) (pIdG : PX.FamilyIdentityCondition Fm) (familyStandingLowerBound : PX.FamilyFirstSumAtLeastOne Fm) (pAbs : PX.PairAbsF Fm) (pCells : PX.CellsF Fm At)
    (pVol : PX.MassVolF Fm Gv) (pMain : PX.MainF Fm g a.CM a.Ce)
    (pM : PX.ModelBasics) (pDec : PX.FamilyExpansionWithConstants Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT Ca)
    (pDens : PX.DensF Fm) (pCnt : PX.CntF Fm Zl cN) (pForm : PX.FormF Fm At Cw Y Vm g.C0 g.Cg g.cb g.Cu g.cT g.CT)
    (pArith : PX.ArithF Fm cN g.C0 g.Cg g.cb g.Cu g.cT g.CT) (familySettingGapBound : PX.FamilyFunctionalOrderWithConstant Fm settingGapConstant) (pRk : PX.RanksF Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT)

    (bMom : PX.Mom Fm) (bHaar : PX.SHaar Fm)
    (bStd : ∀ Cg cb Cu cT CT C0 : ℝ, PX.StdHypS Fm Cg cb Cu cT CT C0 Ch Cβ)
    (bTF : ∀ Cg cb Cu cT CT C0 : ℝ, PX.TFrame Fm Cg cb Cu cT CT C0)

    (familyWeylLawBound : AdmissibleBoundsFromSource.FamilyWeylDimension Fm ⟨g.C0, g.Cg, g.cb, g.Cu, g.cT, g.CT⟩) (familySchurOrthogonality : LocalBesselAndTopKernel.UnfoldingCount Fm) (lWitt : LocalBesselAndTopKernel.FamilySpectralWeights)
    (familyMassFirstBound : LocalBesselAndTopKernel.FamilyMultiplicityOneHypothesis Fm) (weylLawBound : LocalBesselAndTopKernel.FirstSizeStatement) (lDTau : LocalBesselAndTopKernel.FamilyMassTheoremTwo)
    (lDS : LocalBesselAndTopKernel.FamilyDecompositionSumHypothesis Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT) (schurLemma : NonGenericAndKTwoTheorems.adm7) (lMink : NonGenericAndKTwoTheorems.adm11) (familySchurSetting : CayleySignature.admF6 Fm)

    (familyMassIdentity : AdmissibleBoundsFromSource.FamilyTwelfthHypothesis) (familyMassRatio : LocalBesselAndTopKernel.SecondSizeStatement Fm) (familyMassSecondLine : LocalBesselAndTopKernel.BesselFormLine Fm) (familyTheoremThreeBound : LocalBesselAndTopKernel.FamilyThirdTheoremHypothesis Fm C3)
    (iM1' : NonGenericAndKTwoTheorems.FamilyMassFirstHypothesis Fm) (iM2' : NonGenericAndKTwoTheorems.FamilyMassSecondHypothesis Fm) (iSW : LocalBesselAndTopKernel.LocalGenericDensity Fm) (familyMassExponential : NonGenericAndKTwoTheorems.FamilyMassLatticeBound Fm) :
    AdmissibleBoundsFromSource.ConclusionF1 Fm ⟨g.C0, g.Cg, g.cb, g.Cu, g.cT, g.CT⟩ ∧ FrobeniusProjectedBounds.ConclusionF2 Fm g.Cg g.cb g.Cu g.cT g.CT g.C0 := by sorry
