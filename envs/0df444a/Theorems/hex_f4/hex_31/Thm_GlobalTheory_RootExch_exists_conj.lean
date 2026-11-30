-- Prove2me | Theorems.hex_f4.hex_31.Thm_GlobalTheory_RootExch_exists_conj
-- name    : GlobalTheory.RootExch.exists_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:59:19.071036+00:00
-- url     : https://prove2.me/theorems/f431d91b-03d5-5c04-bd0e-56b7dbb6de89
-- title:
--   Root Exch: exists conj
-- statement:
--   The Root Exch construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L118-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PhIUnionTrans.lean#L118-L152

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.RootExch.exists_conj (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) {Φ Φ₁ E : Fin N → Fin N → Prop}
    (hE : ∀ a, ¬ E a a) {u v p q : Fin N} (hpq : E p q)
    (H : ∀ x y, (x = u ∨ Φ x u) → (v = y ∨ Φ v y) → Φ₁ x y ∧ (E x y → x = p ∧ y = q))
    (hunit : ∀ M : Mt g N, InPat Φ₁ M → IsUnit M) (huv : p ≠ u ∨ v ≠ q)
    (H₁ : Subgroup (Gn g N)) (hH₁ : ∀ x, x ∈ H₁ ↔ InPat Φ₁ (x : Mt g N)) (hm)
    (h : Gn g N) (hA : InPat Φ ((h⁻¹ : Gn g N) : Mt g N)) (hB : InPat Φ (h : Mt g N))
    (hne : ((h⁻¹ : Gn g N) : Mt g N) p u * (h : Mt g N) v q ≠ 0) :
    ∃ a a' : H₁, (a' : Gn g N) = h⁻¹ * a * h ∧ patChar ψ E hE H₁ hm a' ≠ patChar ψ E hE H₁ hm a := by sorry
