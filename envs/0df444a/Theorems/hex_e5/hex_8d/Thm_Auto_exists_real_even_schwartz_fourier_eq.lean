-- Prove2me | Theorems.hex_e5.hex_8d.Thm_Auto_exists_real_even_schwartz_fourier_eq
-- name    : Auto.exists_real_even_schwartz_fourier_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:57:35.700346+00:00
-- url     : https://prove2.me/theorems/e58d05f7-48cb-45f7-9493-b61c2baf3735
-- title:
--   Auto: exists real even schwartz fourier eq
-- statement:
--   Construct a real even Schwartz function with a prescribed real-even, compactly supported
--   smooth Fourier profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L177-L214
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L177-L214

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.exists_real_even_schwartz_fourier_eq
    (H : ℝ → ℂ) (hcompact : HasCompactSupport H)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) H)
    (hreal : ∀ x : ℝ, ∃ r : ℝ, H x = r)
    (heven : ∀ x : ℝ, H (-x) = H x) :
    ∃ phi : SchwartzMap ℝ ℝ,
      (∀ xi : ℝ, FourierTransform.fourier (fun x : ℝ => (phi x : ℂ)) xi = H xi) ∧
      ∀ x : ℝ, phi (-x) = phi x := by sorry
