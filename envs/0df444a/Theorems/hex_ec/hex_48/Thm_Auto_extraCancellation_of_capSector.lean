-- Prove2me | Theorems.hex_ec.hex_48.Thm_Auto_extraCancellation_of_capSector
-- name    : Auto.extraCancellation_of_capSector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:47:08.983898+00:00
-- url     : https://prove2.me/theorems/ec480847-89db-5e22-8397-9e8188518c99
-- title:
--   Auto: extra Cancellation of cap Sector
-- statement:
--   **Hypothesis (2.9)** for a family of Schwartz functions with Fourier supports in
--   separated equal-size caps.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L681-L701
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L681-L701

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
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap

theorem Auto.extraCancellation_of_capSector {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hsep : ∀ i j : Fin M, i ≠ j → 11 * w ≤ |c i - c j|)
    (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f n)) ξ)
      ⊆ capSector w (capInterval w (c n))) :
    ExtraCancellation (MeasureTheory.volume : MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin 3))) (fun n x ↦ f n x) := by sorry
