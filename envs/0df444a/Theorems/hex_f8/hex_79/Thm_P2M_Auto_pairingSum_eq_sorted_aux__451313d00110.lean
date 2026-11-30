-- Prove2me | Theorems.hex_f8.hex_79.Thm_P2M_Auto_pairingSum_eq_sorted_aux__451313d00110
-- name    : P2M_Auto_pairingSum_eq_sorted_aux__451313d00110
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:17:18.058314+00:00
-- url     : https://prove2.me/theorems/f87986ff-94af-5143-8fe4-cc1cd1226537
-- title:
--   P2 M Auto pairing Sum eq sorted aux  451313d00110: P2 M Auto pairing Sum eq sorted aux  451313d00110
-- statement:
--   Sorting step with each pair already ordered.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L689-L698
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L689-L698

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem P2M_Auto_pairingSum_eq_sorted_aux__451313d00110 {N : ℕ} (f : Fin N → α → ℂ) {i j k l : Fin N}
    (hij : i < j) (hkl : k < l) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧
      ∀ x : α, pairingSum f i j k l x = pairingSum f a b c d x := by sorry

alias «Auto».«pairingSum_eq_sorted_aux₂» := P2M_Auto_pairingSum_eq_sorted_aux__451313d00110
