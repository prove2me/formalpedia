-- Prove2me | Theorems.hex_db.hex_ca.Thm_CompanionTheory_D_gk_HC_kSpan_top_B
-- name    : CompanionTheory.D.gk.HC.kSpan_top_B
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:43:30.506906+00:00
-- url     : https://prove2.me/theorems/dbca2136-629e-5c78-96f8-1a8db96aeb78
-- title:
--   HC: k Span top B
-- statement:
--   The HC construction uses the k Span top B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/KSpanFinB.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/KSpanFinB.lean#L17-L33

import Definitions.hex_cc.hex_bd.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SecondDerivativeHolds
import Definitions.hex_12.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_KSpanFinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem CompanionTheory.D.gk.HC.kSpan_top_B {x : smD ε σ} (hW : IsKStableSub ε (smE ε σ) (Formalism.REAL.kSpan ε (smE ε σ) x))
    (x' : Formalism.REAL.kSpan ε (smE ε σ) x) {c : ℂ} (hc : c ≠ 0) (hx' : (x' : smD ε σ) = c • x) :
    Formalism.REAL.kSpan ε (resB _ hW) x' = ⊤ := by sorry
