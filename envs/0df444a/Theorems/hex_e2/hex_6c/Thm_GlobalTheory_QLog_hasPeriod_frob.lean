-- Prove2me | Theorems.hex_e2.hex_6c.Thm_GlobalTheory_QLog_hasPeriod_frob
-- name    : GlobalTheory.QLog.hasPeriod_frob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:00:16.863724+00:00
-- url     : https://prove2.me/theorems/e26c84aa-b667-5336-9463-ae6a79ec0b38
-- title:
--   QLog: has Period frob
-- statement:
--   The QLog construction uses the has Period frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmPeriodFrobeniusTwist.lean#L229-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmPeriodFrobeniusTwist.lean#L229-L304

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_8b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffs
import Definitions.hex_00.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueAddSmulMap
import Definitions.hex_71.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEvaluationSubstCompatibleThickening
import Definitions.hex_80.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueSubMemPdIdeal
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithm
import Definitions.hex_d3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPeriodFrobeniusTwist
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLog
open MvPowerSeries
set_option autoImplicit false

theorem GlobalTheory.QLog.hasPeriod_frob : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C]
    [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C]
    [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O →
    ∀ (ε : PreTilt O p) (hε : _root_.GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε), ∀ F : _root_.GlobalTheory.QLog.BFrame ε,
    ∀ (G : _root_.GlobalTheory.PDivGroup p O) (d : ℕ) (c : _root_.GlobalTheory.QLog.Chart G d)
    (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B),
    _root_.GlobalTheory.QLog.IsLift F.θ μ' →
    (∀ i, map F.θ (μ' i) = c.μ i) →
    ∀ (f : MvPowerSeries (Fin d) F.Q) (t : G.Tate) (y : F.B),
    _root_.GlobalTheory.QLog.QL μ' ⊤ f → c.HasPeriod F.θ t f y →
    c.HasPeriod F.θ t
      (_root_.GlobalTheory.QLog.frob p F.s f) (F.σ y) := by sorry
