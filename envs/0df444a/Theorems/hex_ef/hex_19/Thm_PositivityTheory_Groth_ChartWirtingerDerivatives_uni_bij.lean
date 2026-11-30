-- Prove2me | Theorems.hex_ef.hex_19.Thm_PositivityTheory_Groth_ChartWirtingerDerivatives_uni_bij
-- name    : PositivityTheory.Groth.ChartWirtingerDerivatives.uni_bij
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:23:45.272159+00:00
-- url     : https://prove2.me/theorems/ef1979ec-0132-5079-a46a-1ab25588ca41
-- title:
--   Chart Wirtinger Derivatives: uni bij
-- statement:
--   The Chart Wirtinger Derivatives construction uses the uni bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/TriSupportedLe.lean#L205-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/TriSupportedLe.lean#L205-L224

import Mathlib
import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_d3.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_TriSupportedLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.ChartWirtingerDerivatives

theorem PositivityTheory.Groth.ChartWirtingerDerivatives.uni_bij {M I C : Type*} (L : M ≃ I) (c : M → C) (w : M → ℕ) (b : C → ℕ) (f : M → I →₀ ℤ)
    (hb : ∀ m, w m ≤ b (c m)) (h1 : ∀ m, f m (L m) = 1)
    (hlt : ∀ m n, f m (L n) ≠ 0 → c m = c n ∧ (m = n ∨ w m < w n)) :
    Function.Bijective (Finsupp.linearCombination ℤ f) := by sorry
