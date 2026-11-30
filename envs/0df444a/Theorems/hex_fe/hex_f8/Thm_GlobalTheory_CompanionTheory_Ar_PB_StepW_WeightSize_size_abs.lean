-- Prove2me | Theorems.hex_fe.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_WeightSize_size_abs
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepW.WeightSize.size_abs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:06.768311+00:00
-- url     : https://prove2.me/theorems/fef8e73b-7f8d-58de-979b-a7fa030d73d7
-- title:
--   Weight Size: size abs
-- statement:
--   The Weight Size construction uses the size abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackThird.lean#L67-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackThird.lean#L67-L82

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_47.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetGramSubharmonicStatement
import Definitions.hex_d5.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.WeightSize
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepW.WeightSize.size_abs {G : Matrix (Fin N) (Fin N) ℂ} {r c : ℝ} (hr : 1 ≤ r) (hG : G.PosDef)
    (h : (((r ^ c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - G).PosSemidef ∧
      (((r ^ c : ℝ) : ℂ) • G - 1).PosSemidef) :
    (((r ^ |c| : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - G).PosSemidef ∧
      (((r ^ |c| : ℝ) : ℂ) • G - 1).PosSemidef := by sorry
