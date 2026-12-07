-- Prove2me | Theorems.hex_f3.hex_71.Thm_GlobalTheory_DiscEval_psum_succ_shift
-- name    : GlobalTheory.DiscEval.psum_succ_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:35.300474+00:00
-- url     : https://prove2.me/theorems/f3713d8f-5025-5d39-80ac-ccb45311c4f7
-- title:
--   Disc Eval: psum succ shift
-- statement:
--   The Disc Eval construction uses the psum succ shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EvaluationPowerSeriesShift.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EvaluationPowerSeriesShift.lean#L31-L37

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable {p : ℕ} {A K C B : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B]
  {i : C →+* B} {κ : K →+* B} {a : A →+* K}

theorem GlobalTheory.DiscEval.psum_succ_shift (L : PowerSeries K) (x : B) (n : ℕ) :
    psum κ L x (n + 1) = κ (coeff 0 L) + x * psum κ (PowerSeries.mk fun k => coeff (k + 1) L) x n := by sorry
