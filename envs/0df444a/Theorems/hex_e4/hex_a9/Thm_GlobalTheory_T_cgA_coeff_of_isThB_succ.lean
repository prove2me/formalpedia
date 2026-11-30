-- Prove2me | Theorems.hex_e4.hex_a9.Thm_GlobalTheory_T_cgA_coeff_of_isThB_succ
-- name    : GlobalTheory.T.cgA_coeff_of_isThB_succ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:27:06.22779+00:00
-- url     : https://prove2.me/theorems/e4a90d78-e42c-419c-803f-2d28315d6cbc
-- title:
--   T: cg A coeff of is Th B succ
-- statement:
--   The T construction uses the cg A coeff of is Th B succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsThBSuccCoeffCongStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsThBSuccCoeffCongStatement.lean#L8-L10

import Mathlib
import Definitions.hex_ee.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBSuccCoeffCong
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBSuccCoeffCongStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cgA_coeff_of_isThB_succ : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (A : ValuationSubring Ω) (N l : ℕ) [Fact l.Prime], l ≠ 2 → ¬ l ∣ N → 1 ≤ N → ((l : Ω) ∈ A.nonunits) → ∀ (n : ℕ) (b : X.Fn l) (φ φ' : HahnSeries ℚ Ω),
  IsThB X A N l (n + 1) b φ → IsThB X A N l n b φ' → ∀ r, CgA A l n (φ.coeff r) (φ'.coeff r) := by sorry
