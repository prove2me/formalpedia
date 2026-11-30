-- Prove2me | Theorems.hex_e6.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_BStep_move_minor
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CovGraph.BStep.move_minor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:38:27.768305+00:00
-- url     : https://prove2.me/theorems/e6fa6301-8036-5e2c-88ab-e8eb4d4cd106
-- title:
--   BStep: move minor
-- statement:
--   The BStep construction uses the move minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesLiftPoint.lean#L87-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesLiftPoint.lean#L87-L104

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesPullbackStatement
import Definitions.hex_03.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtBasePointStatement
import Definitions.hex_0c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPointsStatement
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
import Definitions.hex_75.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseFunctionValueAtPointStatement
import Definitions.hex_d5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPoint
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
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovGraph.BStep

theorem GlobalTheory.CompanionTheory.Ar.PB.CovGraph.BStep.move_minor {κ : Type} [Fintype κ] {N : ℕ} (P : Finset (Fin N) → Prop)
    (S : Finset (Finset (Fin N))) (hS : ∀ I, I ∈ S ↔ P I) (A : Finset (Fin N) → κ → ℂ)
    (D : Finset (Fin N) → ℂ) (Tm : Finset (Fin N) → Finset (Fin N) → ℂ)
    (μ : Finset (Fin N) → ℂ) (hμ : ∀ I, ¬ P I → μ I = 0) (w : κ → ℂ) (a : ℂ)
    (hA : ∀ I', P I' → ∑ m, A I' m * w m = a * μ I') :
    ∑ m, (∑ I, ∑ I' ∈ S, D I * Tm I I' * A I' m) * w m = a * ∑ I, D I * ∑ I', Tm I I' * μ I' := by sorry
