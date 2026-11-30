-- Prove2me | Theorems.hex_ee.hex_a5.Thm_GlobalTheory_TubeDeriv_jet_dd
-- name    : GlobalTheory.TubeDeriv.jet_dd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:10:20.307313+00:00
-- url     : https://prove2.me/theorems/eea56e04-88da-5f06-8e27-6ce6825af97e
-- title:
--   Tube Deriv: jet dd
-- statement:
--   The Tube Deriv construction uses the jet dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryTubeProductChartHasStrictFDerivAtEntry.lean#L126-L129

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryTubeProductChartHasStrictFDerivAtEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.TubeDeriv
variable {k : ℕ}

theorem GlobalTheory.TubeDeriv.jet_dd (η : ℝ) : Jet (fun x : Par k => (dd η (hv x.2.2) : ℂ)) 1 (fun _ => 0) := by sorry
