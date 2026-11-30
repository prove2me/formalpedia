-- Prove2me | Theorems.hex_e8.hex_84.Thm_Auto_aestronglyMeasurable_bigU
-- name    : Auto.aestronglyMeasurable_bigU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:51:53.646877+00:00
-- url     : https://prove2.me/theorems/e8846a21-6ad5-579c-afdc-fa4b105b3f16
-- title:
--   Auto: aestrongly Measurable big U
-- statement:
--   The Auto construction uses the aestrongly Measurable big U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1337-L1342
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1337-L1342

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]

theorem Auto.aestronglyMeasurable_bigU {M : ℕ} {μ : MeasureTheory.Measure α} {f : Fin M → α → ℂ}
    (hf : ∀ n, MeasureTheory.MemLp (f n) 4 μ) (s : ℕ) :
    MeasureTheory.AEStronglyMeasurable (fun x ↦ bigU f s x) μ := by sorry
