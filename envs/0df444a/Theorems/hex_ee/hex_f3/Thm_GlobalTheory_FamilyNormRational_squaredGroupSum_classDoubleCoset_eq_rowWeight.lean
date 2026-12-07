-- Prove2me | Theorems.hex_ee.hex_f3.Thm_GlobalTheory_FamilyNormRational_squaredGroupSum_classDoubleCoset_eq_rowWeight
-- name    : GlobalTheory.FamilyNormRational.squaredGroupSum_classDoubleCoset_eq_rowWeight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:29.4284+00:00
-- url     : https://prove2.me/theorems/eef3923b-8167-53f3-a774-84ceeed981b7
-- title:
--   Family Norm Rational: squared Group Sum class Double Coset eq row Weight
-- statement:
--   The Family Norm Rational construction uses the squared Group Sum class Double Coset eq row Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FamilyGroupSumFactorsRowWeightAmplitudeProof.lean#L50-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FamilyGroupSumFactorsRowWeightAmplitudeProof.lean#L50-L181

import Mathlib
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_52.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstT
import Definitions.hex_f0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalAmplitudeEqLocalAmplitudesStatement
import Definitions.hex_2e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowDoubleCosetSumNormSqBoundStatement
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagTermInvariantsConstOnRationalDoubleCosetStatement
import Definitions.hex_64.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalIntegralsTermsOneDoubleCosetStatement
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGlobalCoordinatesRationalFlagPairStatement
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermMovesToBaseFramesUpToUnitriangularStatement
import Definitions.hex_35.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubleCosetEqIffIsometryUnipotentTranslateStatement
import Definitions.hex_82.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowTermAmplitudeEqMassMulPhaseStatement
import Definitions.hex_29.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScaleNormalisedLocalReadingStatement
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPairStatement
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsAtPointOfRelevantTermRelevantFiniteStatement
import Definitions.hex_e5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericFamilyClassesDetermineRowsStatement
import Definitions.hex_3d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamilyGroupSumFactorsRowWeightAmplitudeProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
  Formalism.L2.SG.FamDefs Formalism.MainNotions.S.LocNG GlobalTheory.HL GlobalTheory.LocOver GlobalTheory.SnFam
open GlobalTheory GlobalTheory.FamilyNormRational
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FamilyNormRational.squaredGroupSum_classDoubleCoset_eq_rowWeight : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), Formalism.MainNotions.S.Cnt.Stand D u u' → 4 * D.R.rS + 7 ≤ D.R.k →
    ConcTie X Y → ∀ ν, Formalism.L2.SG.RealObj.NuQPin X u u' ν → ∀ s : X.B.I.Ginf → NNReal, (∀ γ, 0 < s γ) →
    (∀ w : Point D.host.E (D.R.rS + 1), (∃ g, Formalism.L2.SG.RealObj.IsPtRep X u u' w g) →
      (s (Formalism.L2.SG.RealObj.gamW X u u' w) : ℝ) = (((X.B.g : ℝ) ^ (D.R.f * Fintype.card (Formalism.L2.SG.RealObj.FreeE w)))⁻¹)) →
    ∀ (K : Type) (S : Prop → Prop) (TS : Set (TauC Y u u')) (cls : TauC Y u u' → K), FamQ Y u u' S TS cls →
    ∀ γ : PN.Pts D.host.E D.R.rS, HasPt Y u u' TS γ →
    ∀ Fm : LocFam (zOf Y) K (NuC D), FamTie TS cls (nmlOf Y u u') γ Fm →
    ∀ (c : K) (n : NuC D), a2F Y u u' TS cls (sc s ν) c γ n = a2W Fm.toL (ampQ S Fm.toL) c n := by sorry
