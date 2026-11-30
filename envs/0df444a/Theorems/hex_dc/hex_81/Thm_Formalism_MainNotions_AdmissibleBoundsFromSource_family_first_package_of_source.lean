-- Prove2me | Theorems.hex_dc.hex_81.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_first_package_of_source
-- name    : Formalism.MainNotions.AdmissibleBoundsFromSource.family_first_package_of_source
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:51:29.228296+00:00
-- url     : https://prove2.me/theorems/dc81ad62-33cd-4abb-bfa4-56945bdda644
-- title:
--   Admissible Bounds From Source: family first package of source
-- statement:
--   The Admissible Bounds From Source construction uses the family first package of source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ThresholdCubicInequalitySignPattern.lean#L1414-L1436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ThresholdCubicInequalitySignPattern.lean#L1414-L1436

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

theorem Formalism.MainNotions.AdmissibleBoundsFromSource.family_first_package_of_source (g : UniformConstantsAndStatements.Given) (ca : AdmissibleBoundsFromSource.AdmC)
    (pExp : PX.ExpF Fm) (pId : PX.IdCellF Fm) (p2a : PX.TwoAF Fm) (familyVolumeLowerBound : PX.FamilyVanishingCondition Fm) (pIdG : PX.FamilyIdentityCondition Fm)
    (familyStandingLowerBound : PX.FamilyFirstSumAtLeastOne Fm) (pAbs : PX.PairAbsF Fm)
    (lWeyl : AdmissibleBoundsFromSource.FamilyWeylDimension Fm ⟨g.C0, g.Cg, g.cb, g.Cu, g.cT, g.CT⟩) (iMass : AdmissibleBoundsFromSource.FamilyTwelfthHypothesis)
    (h29b : NonGenericAndKTwoTheorems.Conclusion2Family Fm) (h29c : NonGenericAndKTwoTheorems.Conclusion3Family Fm) (h28 : AuxiliaryNormPrimes.OrbitValuationBound Fm ca.cL)
    (hN1 : UniformConstantsAndStatements.ConclusionF1 Fm g ca.cN ca.CN) (hN2 : UniformConstantsAndStatements.ConclusionF2 Fm g ca.CE)
    (h27 : LocalBesselAndTopKernel.ConclusionF1 Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.CA ca.CA' ca.Ce)
    (h27a : LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT) (h27b : LocalBesselAndTopKernel.TheoremThreePassage Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.C1)
    (h27c : LocalBesselAndTopKernel.FamilyLowestKType Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.C2)
    (h27f : LocalBesselAndTopKernel.FamilyLocalBesselBoundWithCharacter Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.c5 ca.CA)
    (h27g : LocalBesselAndTopKernel.FamilyTopBound Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT ca.ep0 ca.CV) :
    AdmissibleBoundsFromSource.FirstFiltrationHypotheses Fm ⟨g.C0, g.Cg, g.cb, g.Cu, g.cT, g.CT⟩ ca := by sorry
