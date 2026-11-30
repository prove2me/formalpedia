-- Prove2me | Theorems.hex_e9.hex_5b.Thm_PositivityTheory_Xgp_W_exists_rows
-- name    : PositivityTheory.Xgp.W.exists_rows
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:08.215129+00:00
-- url     : https://prove2.me/theorems/e95b1d8f-fbd1-582d-944c-6f820d8b881f
-- title:
--   W: exists rows
-- statement:
--   The W construction uses the exists rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L85-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorUpdateColLin.lean#L85-L176

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}

theorem PositivityTheory.Xgp.W.exists_rows {k : Type} [Field k] (M : Matrix (Fin N) (Fin N) k) (hM : IsBlockDiag j M) (hd : M.det ≠ 0) :
    ∃ ρ : Fin N → Fin N, (∀ a, ((ρ a : ℕ) < N - j ↔ (a : ℕ) < N - j)) ∧ ∀ b : Fin N,
      ((M.submatrix ρ id).submatrix
        (Subtype.val : {a : Fin N // a ≤ b ∧ ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)} → Fin N) Subtype.val).det ≠ 0 := by sorry
