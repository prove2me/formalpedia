-- Prove2me | Theorems.hex_f2.hex_30.Thm_UpperTheory_exists_finite_span_kummerSelmer_representatives
-- name    : UpperTheory.exists_finite_span_kummerSelmer_representatives
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:46:25.697962+00:00
-- url     : https://prove2.me/theorems/f2307404-ba1e-5f9b-9392-9ce3053f6870
-- title:
--   Upper Theory: exists finite span kummer Selmer representatives
-- statement:
--   The Upper Theory construction uses the exists finite span kummer Selmer representatives property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFiniteSpanKummerSelmerRepresentatives.lean#L13-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFiniteSpanKummerSelmerRepresentatives.lean#L13-L75

import Mathlib
import Definitions.hex_e5.hex_54.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_IsChart
import Definitions.hex_7a.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFiniteSpanKummerSelmerRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.FunctionField UpperTheory.Et.Sel
open scoped TensorProduct

theorem UpperTheory.exists_finite_span_kummerSelmer_representatives :
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [IsFunctionField k K] (q : ℕ) [NeZero q], ∃ (n : ℕ) (v : Fin n → K), ∀ f ∈ SelAll k K q, ∃ g ∈ SelAll k K q, (∃ c : Fin n → k, (g : K) = ∑ i, c i • v i) ∧ ∃ u : Kˣ, f = g * u ^ q := by sorry
