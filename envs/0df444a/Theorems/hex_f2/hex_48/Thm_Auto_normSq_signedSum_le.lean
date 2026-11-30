-- Prove2me | Theorems.hex_f2.hex_48.Thm_Auto_normSq_signedSum_le
-- name    : Auto.normSq_signedSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:13.844395+00:00
-- url     : https://prove2.me/theorems/f24870c7-98f0-5c1d-8d0f-a75b87257c5c
-- title:
--   Auto: norm Sq signed Sum le
-- statement:
--   Combining the kernel representation with weighted Cauchy-Schwarz.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1677-L1689
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1677-L1689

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
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
omit [MeasurableSpace α]

theorem Auto.normSq_signedSum_le {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    ‖signedSum f m x‖ ^ 2
      ≤ hilbertKernelL1 N *
          ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2 := by sorry
