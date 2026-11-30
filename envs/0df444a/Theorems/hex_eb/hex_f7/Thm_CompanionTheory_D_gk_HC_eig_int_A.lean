-- Prove2me | Theorems.hex_eb.hex_f7.Thm_CompanionTheory_D_gk_HC_eig_int_A
-- name    : CompanionTheory.D.gk.HC.eig_int_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:30.664843+00:00
-- url     : https://prove2.me/theorems/ebf7d5bb-7102-51de-8b64-902d83c55b75
-- title:
--   HC: eig int A
-- statement:
--   The HC construction uses the eig int A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/NilpotentOfPowerTraces.lean#L84-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/NilpotentOfPowerTraces.lean#L84-L127

import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS Module.End
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem CompanionTheory.D.gk.HC.eig_int_A (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) (a : Fin n) {w : smD ε σ} (hw : w ≠ 0) {c : ℂ}
    (hc : smE ε σ a a w = c • w) : ∃ m : ℤ, c = m := by sorry
