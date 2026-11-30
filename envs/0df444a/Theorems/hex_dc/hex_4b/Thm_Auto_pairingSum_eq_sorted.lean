-- Prove2me | Theorems.hex_dc.hex_4b.Thm_Auto_pairingSum_eq_sorted
-- name    : Auto.pairingSum_eq_sorted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:17:32.260733+00:00
-- url     : https://prove2.me/theorems/dc4ba5b9-052c-5bcf-91d9-76b2d66ac8f0
-- title:
--   Auto: pairing Sum eq sorted
-- statement:
--   Every quadruple of distinct indices can be sorted without changing the pairing sum.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L701-L718
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L701-L718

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

theorem Auto.pairingSum_eq_sorted {N : ℕ} (f : Fin N → α → ℂ) {i j k l : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧
      ∀ x : α, pairingSum f i j k l x = pairingSum f a b c d x := by sorry
