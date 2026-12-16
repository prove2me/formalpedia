-- Prove2me | Theorems.hex_fa.hex_20.Thm_GlobalTheory_T_flag_variety_analytic_system_exists
-- name    : GlobalTheory.T.flag_variety_analytic_system_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T23:08:52.960065+00:00
-- url     : https://prove2.me/theorems/fa209d5f-ae53-52da-8fac-cb7f63bce54b
-- title:
--   T: flag variety analytic system exists
-- statement:
--   The T construction uses the flag variety analytic system exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagVarietyAnalyticSystemExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagVarietyAnalyticSystemExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5e.hex_66.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyAnalyticSystemExists
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_2d.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyAnalyticSystemExistsStatement
import Theorems.hex_09.hex_12.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_line_ae198cc5be7f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_variety_analytic_system_exists : Inputs → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] [Nonempty Ψ] (N : ℕ), 2 ≤ N → ∃ (d : ℕ) (S : AnSys (d + 1) (Ψ × Fin N)) (Re : Realis S (PFl Ψ N)), d + 1 = antisymDegree Ψ N ∧ Re.deg = 1 ∧ (∀ p, Re.ref p = yLineFl Ψ N p) ∧ (∀ p t, Re.line p t = yLineFl Ψ N p) ∧ Nonempty (FlagSys Re N) := by sorry
