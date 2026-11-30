-- Prove2me | Theorems.hex_ed.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Blocks_stepOf_injective
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Blocks.stepOf_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:26:41.95667+00:00
-- url     : https://prove2.me/theorems/ed2e6db2-5716-580a-b9a6-ee14dc4b5584
-- title:
--   Blocks: step Of injective
-- statement:
--   The Blocks construction uses the step Of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlkFProperStepInjectiveBlockDiag.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlkFProperStepInjectiveBlockDiag.lean#L17-L33

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_56.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlkFProperStepInjectiveBlockDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Blocks
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Blocks.stepOf_injective (Ψ : Type) (p q : ℕ) : Function.Injective (stepOf Ψ p q) := by sorry
