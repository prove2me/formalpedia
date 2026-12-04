-- Prove2me | Theorems.hex_fc.hex_b1.Thm_GlobalTheory_CellMinorLine_side_kappa
-- name    : GlobalTheory.CellMinorLine.side_kappa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:47:37.591823+00:00
-- url     : https://prove2.me/theorems/fcb1ca4d-fb06-51db-be14-0187491e9a2b
-- title:
--   Cell Minor Line: side kappa
-- statement:
--   The Cell Minor Line construction uses the side kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstNormAddSubsetIndicatorLe.lean#L341-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstNormAddSubsetIndicatorLe.lean#L341-L400

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowth
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_7f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_9c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModel
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPeriodPositivityStatement
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBesselStatement
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRepStatement
import Definitions.hex_5c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapPairingBoundStatement
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Definitions.hex_40.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusCommutesWithUnipotentStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHypsStatement
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeProportional
import Definitions.hex_10.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegreeNearParameterBoundStatement
import Definitions.hex_7d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHyps
import Definitions.hex_51.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassBoundLowTypesAltBis
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingEqLeadingMinor
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistancesStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstNormAddSubsetIndicatorLe
import Theorems.hex_1c.hex_cd.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Hsq
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellMinorLine
open GlobalTheory.BesselMove
variable {k r q0 : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
  {z : Fin (2 * r + k + 1) → ℂ} {π : MM k r → (Wp →L[ℂ] Wp)} {μW μN μG νq : Measure (Mt k r)} {t : MM k r}

theorem GlobalTheory.CellMinorLine.side_kappa (hH : Hyps) (ht : t ∈ GG k r) {lam u u' b bv ga h F F' l₁ m₁ dg dg'} {μN' : Measure (Mt k r)}
    (hS : Setup (k := k) (r := r) lam u b bv ga h q0 z π μW μN' μG
      (νq.map fun x => fun i j => (t⁻¹ * Matrix.of x) i j) F l₁ dg)
    (hS' : Setup (k := k) (r := r) lam u' b bv ga h q0 z π μW μN' μG
      (νq.map fun x => fun i j => (t⁻¹ * Matrix.of x) i j) F' m₁ dg')
    {l : ℕ} (hl : l ≤ r + 1) (hFF : l = 0 ∨ (F' = F ∧ HEq m₁ l₁ ∧ dg' = dg)) {ν} (hν : n1 ν + (r + 1) * (r + 2) ≤ q0)
    {io pr ep} (hT : TensH (cmp l) (cmp l (Hpk k r)) (F ν) (fun I : Sub (2 * r + k + 1) l => F' (ν + eZ I.1)) io pr ep)
    {S : ℂ} (hω : cmp l t⁻¹ *ᵥ (wedge fun a : Fin l => fvec k r z (Fin.castLE hl a)) =
      S • wedge fun a : Fin l => fvec k r z (Fin.castLE hl a))
    (hnz : ∃ v, (F ν).KFin v ∧ l₁ ν ((F ν).σ t⁻¹ v) ≠ 0) (I : Sub (2 * r + k + 1) l) :
    ∃ κ₀ : ℂ, (∀ v ∈ (F ν).sm, m₁ (ν + eZ I.1) ((F' (ν + eZ I.1)).σ t⁻¹
        (∑ c, pr I c (tm (F ν) (wedge fun a : Fin l => fvec k r z (Fin.castLE hl a)) v c))) =
          κ₀ • l₁ ν ((F ν).σ t⁻¹ v)) ∧
      ‖κ₀‖ ^ 2 * dg ν / dg' (ν + eZ I.1) ≤ ‖S‖ ^ 2 * Hsq r (Tz k r z) b ^ l ∧
      (κ₀ ≠ 0 → ∀ v ∈ (F' (ν + eZ I.1)).sm,
        l2SG νq (fun g => m₁ (ν + eZ I.1) ((F' (ν + eZ I.1)).σ t⁻¹ ((F' (ν + eZ I.1)).σ g v))) =
          ENNReal.ofReal (‖v‖ ^ 2 / dg' (ν + eZ I.1))) := by sorry
