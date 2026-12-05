-- Prove2me | Theorems.hex_ea.hex_75.Thm_GlobalTheory_FlagAnti_swapAt_conj
-- name    : GlobalTheory.FlagAnti.swapAt_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:56:59.030676+00:00
-- url     : https://prove2.me/theorems/ea75e9f5-6011-5342-ae75-d05b0a7e25cd
-- title:
--   Flag Anti: swap At conj
-- statement:
--   The Flag Anti construction uses the swap At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L42-L49

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagAnti.swapAt_conj (τ : ι) {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) :
    swapAt τ b c ∘ swapAt τ a b ∘ swapAt τ b c = swapAt τ a c := by sorry
