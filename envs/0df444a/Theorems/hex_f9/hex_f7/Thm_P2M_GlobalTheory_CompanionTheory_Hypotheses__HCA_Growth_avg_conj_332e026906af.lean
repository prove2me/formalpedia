-- Prove2me | Theorems.hex_f9.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_conj_332e026906af
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_conj_332e026906af
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:04:31.833463+00:00
-- url     : https://prove2.me/theorems/f9f7bc9c-aa72-516c-bc38-697e9f17f9ac
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Growth avg conj 332e026906af: P2 M Global Theory Companion Theory Hypotheses  HCA Growth avg conj 332e026906af
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Growth avg conj 332e026906af construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Growth avg conj 332e026906af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean#L31-L37

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {μ : Measure G} {φ B : G → ℝ} {ρ : G → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_conj_332e026906af (x y : H) : avgForm μ φ ρ y x = star (avgForm μ φ ρ x y) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Growth».«avg_conj» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_conj_332e026906af
