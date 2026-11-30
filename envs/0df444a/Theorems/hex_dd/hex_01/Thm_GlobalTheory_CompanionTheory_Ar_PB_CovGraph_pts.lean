-- Prove2me | Theorems.hex_dd.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_pts
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CovGraph.pts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:58:43.229564+00:00
-- url     : https://prove2.me/theorems/dd0196c8-92ff-5b54-8263-3ce776bc37d4
-- title:
--   Cov Graph: pts
-- statement:
--   The Cov Graph construction uses the pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticNinth.lean#L57-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverArithmeticNinth.lean#L57-L126

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_56.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEqStatement
import Definitions.hex_d9.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBlockFieldEqStatement
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ScaledCoordinatesValueAtPointStatement
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
import Definitions.hex_49.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPointStatement
import Definitions.hex_c2.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBaseBlockValueStatement
import Definitions.hex_0c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPointsStatement
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph

theorem GlobalTheory.CompanionTheory.Ar.PB.CovGraph.pts : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M), ∀ z ∈ mcPts (mCoordIdeal y'), ∀ w ∈ mcPts (mCoordIdeal y), CovMap.IsImg Cv z w →
    pairV w z ∈ mcPts (mCoordIdeal (pairV (transPt Cv) y')) := by sorry
