-- Prove2me | Theorems.hex_dd.hex_1e.Thm_PositivityTheory_Xgp_c_algsq_LC_prod_dy
-- name    : PositivityTheory.Xgp.c_algsq.LC.prod_dy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:06.061067+00:00
-- url     : https://prove2.me/theorems/dd1eaef8-c3c3-59e5-b61b-2159b8bcd66a
-- title:
--   LC: prod dy
-- statement:
--   The LC construction uses the prod dy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L229-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L229-L246

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_algsq PositivityTheory.Xgp.c_algsq.LC
open GlobalTheory.CompanionTheory.Ar.PB.CPts
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j) {L : Type} [Field L]

theorem PositivityTheory.Xgp.c_algsq.LC.prod_dy (e : K → L) (p : Ψ × Fin N) :
    ∏ k, e k ^ M.dy p k = (∏ k : NonPluckerBlocks M.blk, e k.1 ^ M.b p k)⁻¹ * (M.blk p).elim 1 e := by sorry
