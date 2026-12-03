-- Prove2me | Theorems.hex_f9.hex_ec.Thm_P2M_PositivityTheory_Xgp_c_sqsys_Sw_wCo_v__1a33a3ceabf9
-- name    : P2M_PositivityTheory_Xgp_c_sqsys_Sw_wCo_v__1a33a3ceabf9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T00:59:37.588149+00:00
-- url     : https://prove2.me/theorems/f9ec7c90-254b-5465-b904-b027123a3b89
-- title:
--   P2 M Positivity Theory Xgp c sqsys Sw w Co v  1a33a3ceabf9: P2 M Positivity Theory Xgp c sqsys Sw w Co v  1a33a3ceabf9
-- statement:
--   The P2 M Positivity Theory Xgp c sqsys Sw w Co v  1a33a3ceabf9 construction uses the P2 M Positivity Theory Xgp c sqsys Sw w Co v  1a33a3ceabf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/BlockFnFieldCompLe.lean#L209-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/BlockFnFieldCompLe.lean#L209-L231

import Mathlib
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp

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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {M : FlagModel y Ψ N j} {τ : Ψ} {a b : Fin N} {k₀ : K} {ca cb : Fin N}

theorem P2M_PositivityTheory_Xgp_c_sqsys_Sw_wCo_v__1a33a3ceabf9 (S : Sw M τ a b k₀ ca cb) :
    M.wCo (τ, a) k₀ ca cb RatFunc.X ∘ v₁ k₀ =
      ptOf M ((algebraMap Φ (RatFunc Φ)).comp (algebraMap M.Ω Φ)) (flag₁ M.g τ ca cb) := by sorry

alias «PositivityTheory».«Xgp».«c_sqsys».«Sw».«wCo_v₁» := P2M_PositivityTheory_Xgp_c_sqsys_Sw_wCo_v__1a33a3ceabf9
