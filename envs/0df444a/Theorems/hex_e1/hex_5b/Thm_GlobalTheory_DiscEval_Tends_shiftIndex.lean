-- Prove2me | Theorems.hex_e1.hex_5b.Thm_GlobalTheory_DiscEval_Tends_shiftIndex
-- name    : GlobalTheory.DiscEval.Tends.shiftIndex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:48:11.151674+00:00
-- url     : https://prove2.me/theorems/e15b01d3-5fb2-52f5-aef1-d8474559c186
-- title:
--   Tends: shift Index
-- statement:
--   The Tends construction uses the shift Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EvaluationPowerSeriesShift.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EvaluationPowerSeriesShift.lean#L28-L29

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

theorem GlobalTheory.DiscEval.Tends.shiftIndex {s : ℕ → B} {y : B} (h : Tends p i s y) : Tends p i (fun n => s (n + 1)) y := by sorry
