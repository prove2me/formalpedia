-- Prove2me | Theorems.hex_ee.hex_26.Thm_GlobalTheory_TrivialValuationTest_ord_nonneg_of_bddBelow
-- name    : GlobalTheory.TrivialValuationTest.ord_nonneg_of_bddBelow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:19.210744+00:00
-- url     : https://prove2.me/theorems/ee2695ef-c77b-5a2c-be70-5779e90a3a35
-- title:
--   Trivial Valuation Test: ord nonneg of bdd Below
-- statement:
--   The Trivial Valuation Test construction uses the ord nonneg of bdd Below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/RegularityFirstClauseBot.lean#L49-L62

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.TrivialValuationTest.ord_nonneg_of_bddBelow {C : ((E →+* ℂ) × ℕ → ℕ) → ℕ → Submodule c.F (Rul Xo c)} (h : RegularityR1Quotient Xo c C)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ C a n) (la : HeightOneSpectrum (𝓞 c.F)) (N : ℕ)
    (hb : ∀ v ∈ valSet Xo c (algCls Xo c) la, ((-(N : ℝ) : ℝ) : EReal) ≤ v f) (q : QPt Xo c) :
    0 ≤ ordQ Xo c q f := by sorry
