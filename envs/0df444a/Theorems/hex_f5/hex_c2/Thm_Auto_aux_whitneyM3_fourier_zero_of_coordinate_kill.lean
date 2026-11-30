-- Prove2me | Theorems.hex_f5.hex_c2.Thm_Auto_aux_whitneyM3_fourier_zero_of_coordinate_kill
-- name    : Auto.aux_whitneyM3_fourier_zero_of_coordinate_kill
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:21.372969+00:00
-- url     : https://prove2.me/theorems/f5c200c0-ec02-55f5-b519-d9e5c32670fa
-- title:
--   Auto: aux whitney M3 fourier zero of coordinate kill
-- statement:
--   The Auto construction uses the aux whitney M3 fourier zero of coordinate kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4450-L4477
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4450-L4477

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitneyM3_fourier_zero_of_coordinate_kill
    (K : RealPlane → ℝ) (p f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 2))
    (hformula : aux_planeFourier
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) z =
        aux_planeFourier K z -
          (2 * (FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 1)) -
            FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 1)))
    (q : Fin 2)
    (hKzero : aux_planeFourier K z = 0)
    (hpzero : FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z q) = 0)
    (hfzero : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z q) = 0) :
    aux_planeFourier
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) z = 0 := by sorry
