-- Prove2me | Theorems.hex_fa.hex_90.Thm_GlobalTheory_Shin_isChar_J_of_reg
-- name    : GlobalTheory.Shin.isChar_J_of_reg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:54:31.039639+00:00
-- url     : https://prove2.me/theorems/fa90176e-bb30-550a-aa63-2d3075a44963
-- title:
--   Shin: is Char J of reg
-- statement:
--   The Shin construction uses the is Char J of reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCharacterHarishChandraProductCuspidalGLOfRegul.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCharacterHarishChandraProductCuspidalGLOfRegul.lean#L13-L28

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLIsCharacterStatement
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLIsCharacterNormOneOfRegularStatement
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacterHarishChandraProductCuspidalGLOfRegul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin
open Polynomial SemidirectProduct
open scoped Classical

theorem GlobalTheory.Shin.isChar_J_of_reg : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ), (∀ x y : AlgebraicClosure F, x ≠ 0 → y ≠ 0 → θ x = θ y → x = y) → ∀ L : List (ℕ × ℕ), (∀ p ∈ L, 0 < p.1 ∧ _root_.GlobalTheory.Shin.Reg (Nat.card F) p.1 p.2) → ∀ n, n = _root_.GlobalTheory.Shin.deg L → _root_.GlobalTheory.BI.IsChar ℂ ℂ (_root_.GlobalTheory.Shin.J θ L n) := by sorry
