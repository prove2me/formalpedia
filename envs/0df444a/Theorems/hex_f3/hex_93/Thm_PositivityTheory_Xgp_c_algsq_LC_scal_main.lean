-- Prove2me | Theorems.hex_f3.hex_93.Thm_PositivityTheory_Xgp_c_algsq_LC_scal_main
-- name    : PositivityTheory.Xgp.c_algsq.LC.scal_main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:17.599342+00:00
-- url     : https://prove2.me/theorems/f3930683-b801-552a-8afe-9919a9f7a67b
-- title:
--   LC: scal main
-- statement:
--   The LC construction uses the scal main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L63-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorEmpty.lean#L63-L220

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
variable {N j : ℕ} {a b ca cb : Fin N} {L : Type} [Field L]

theorem PositivityTheory.Xgp.c_algsq.LC.scal_main {Ψ : Type} [DecidableEq Ψ] (τ : Ψ) (hj : j ≤ N) (hb : (b : ℕ) = a + 1)
    (hab : (b : ℕ) < j ∨ j ≤ (a : ℕ)) (hca : (ca : ℕ) = lastCol N j a) (hcb : (cb : ℕ) = ca + 1)
    {T B g U V : Matrix (Fin N) (Fin N) L} (hT : IsBlockDiag j T) (hTd : T.det ≠ 0) (hB : IsBlockDiag j B)
    (hU : IsBlockDiag j U) (hUt : U.BlockTriangular id) (hUd : ∀ c, U c c ≠ 0) (e : T * B = g * U) {x s : L}
    (hx : x * (U ca ca + s * U ca cb) = s * U cb cb)
    (hV : (1 + Matrix.single cb ca x) * V = U * (1 + Matrix.single cb ca s)) (υ : Fin N → L) :
    x * ((∏ c ∈ stepCols N j a, V c c) / ∏ c ∈ stepCols N j a, U c c) *
      ∏ i, (if IsProperStep N j i then (detFac j i T * ∏ c ∈ stepCols N j i, U c c)⁻¹
        else υ i / detFac j i T * facM j a g i) ^ xiCoef τ a (τ, i) =
      s * ((∏ i : Fin N, if (i : ℕ) + 1 = a then (if IsProperStep N j i then 1 else υ i * facM j a B i) else 1) *
        if IsProperStep N j b then 1 else υ b * facM j a B b) := by sorry
