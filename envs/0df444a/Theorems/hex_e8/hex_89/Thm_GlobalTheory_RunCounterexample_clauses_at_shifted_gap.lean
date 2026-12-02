-- Prove2me | Theorems.hex_e8.hex_89.Thm_GlobalTheory_RunCounterexample_clauses_at_shifted_gap
-- name    : GlobalTheory.RunCounterexample.clauses_at_shifted_gap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:53:26.655132+00:00
-- url     : https://prove2.me/theorems/e88980b1-b0ff-5399-81d0-7aa4d6bc2213
-- title:
--   Run Counterexample: clauses at shifted gap
-- statement:
--   The Run Counterexample construction uses the clauses at shifted gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/WindowsAllowOffCentre.lean#L58-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/WindowsAllowOffCentre.lean#L58-L82

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_68.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_WindowsAllowOffCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunCounterexample
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {Q : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}

theorem GlobalTheory.RunCounterexample.clauses_at_shifted_gap (T : ParamsT D L P) (hK : DV.KapDef D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    4 * (T.TO : ℝ) ^ 2 + D.R.t + 1 ≤ LevelStarExponents.h0 L - 4 ∧
    (∀ τ (i : Fin (D.R.sigW j).1), i.1 + 1 = (D.R.sigW j).1 →
      (LevelStarExponents.h0 L - 4) / 2 - ((D.R.t : ℝ) + 1) / 2 ≤ ((Cons.kaR T hK j).aP τ i : ℝ)) ∧
    (∀ τ (i : Fin (D.R.sigW j).2), i.1 + 1 = (D.R.sigW j).2 →
      (LevelStarExponents.h0 L - 4) / 2 - ((D.R.t : ℝ) + 1) / 2 ≤ ((Cons.kaR T hK j).aM τ i : ℝ)) := by sorry
