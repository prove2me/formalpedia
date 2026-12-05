-- Prove2me | Theorems.hex_e2.hex_a3.Thm_GlobalTheory_FlagAnti_le_sum_of_injective
-- name    : GlobalTheory.FlagAnti.le_sum_of_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:56:43.975507+00:00
-- url     : https://prove2.me/theorems/e2a33c61-d770-5984-9c2a-6137d0dd5eaf
-- title:
--   Flag Anti: le sum of injective
-- statement:
--   The Flag Anti construction uses the le sum of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L28-L32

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

theorem GlobalTheory.FlagAnti.le_sum_of_injective {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) : n * (n - 1) / 2 ≤ ∑ i, f i := by sorry
