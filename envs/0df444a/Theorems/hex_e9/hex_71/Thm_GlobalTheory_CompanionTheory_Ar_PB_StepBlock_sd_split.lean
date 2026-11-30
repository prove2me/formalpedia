-- Prove2me | Theorems.hex_e9.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_split
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepBlock.sd_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:00:22.316969+00:00
-- url     : https://prove2.me/theorems/e9717db0-b9b6-5132-9a30-c86e8eb0b92d
-- title:
--   Step Block: sd split
-- statement:
--   The Step Block construction uses the sd split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean#L24-L34

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepBlock.sd_split (T : Matrix (Fin N) (Fin N) ℂ) (P Q : Fin N → Prop) [DecidablePred P] [DecidablePred Q]
    (hz : ∀ a b, P a → P b → ¬ Q a → Q b → T a b = 0) :
    sd T P = sd T (fun a => P a ∧ Q a) * sd T (fun a => P a ∧ ¬ Q a) := by sorry
