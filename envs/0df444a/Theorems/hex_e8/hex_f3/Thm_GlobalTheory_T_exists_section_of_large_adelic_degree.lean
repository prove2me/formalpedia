-- Prove2me | Theorems.hex_e8.hex_f3.Thm_GlobalTheory_T_exists_section_of_large_adelic_degree
-- name    : GlobalTheory.T.exists_section_of_large_adelic_degree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:32:08.182791+00:00
-- url     : https://prove2.me/theorems/e8f3f61d-df9a-5c0d-a88b-06200624862b
-- title:
--   T: exists section of large adelic degree
-- statement:
--   The T construction uses the exists section of large adelic degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionOfLargeAdelicDegreeStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionOfLargeAdelicDegreeStatement.lean#L10-L12

import Mathlib
import Definitions.hex_98.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfLargeAdelicDegree
import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_8d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfLargeAdelicDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_section_of_large_adelic_degree : ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F →
  ∃ γ : ℕ, ∀ (n : ℕ) (g : Place k F → Matrix (Fin n) (Fin n) F), admitted g → (n : ℤ) * γ < deg g → ∃ p : Fin n → F, p ≠ 0 ∧ ∀ (v : Place k F) (i : Fin n), v.1 ((g v).mulVec p i) ≤ 1 := by sorry
