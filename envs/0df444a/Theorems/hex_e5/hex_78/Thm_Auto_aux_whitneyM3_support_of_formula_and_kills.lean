-- Prove2me | Theorems.hex_e5.hex_78.Thm_Auto_aux_whitneyM3_support_of_formula_and_kills
-- name    : Auto.aux_whitneyM3_support_of_formula_and_kills
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:00:25.205404+00:00
-- url     : https://prove2.me/theorems/e57821fc-5982-5e57-a3ba-aa3955904140
-- title:
--   Auto: aux whitney M3 support of formula and kills
-- statement:
--   The Auto construction uses the aux whitney M3 support of formula and kills property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4479-L4504
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4479-L4504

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

theorem Auto.aux_whitneyM3_support_of_formula_and_kills
    (K : RealPlane → ℝ) (p f : ℝ → ℝ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hgap : (2 : ℝ) ^ 11 * s ≤ t)
    (hformula : ∀ z : EuclideanSpace ℝ (Fin 2),
      aux_planeFourier (fun v => K v - (2 * tensorSquare f v - tensorSquare p v)) z =
        aux_planeFourier K z -
          (2 * (FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z 1)) -
            FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 0) *
              FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z 1)))
    (hKkill : ∀ (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      64 * t⁻¹ < |z q| → aux_planeFourier K z = 0)
    (hpkill : ∀ (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      64 * t⁻¹ < |z q| →
        FourierTransform.fourier (fun x : ℝ => (p x : ℂ)) (z q) = 0)
    (hfkill : ∀ (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      64 * t⁻¹ < |z q| →
        FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (z q) = 0) :
    Function.support (aux_planeFourier
      (fun v => K v - (2 * tensorSquare f v - tensorSquare p v))) ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * s⁻¹} := by sorry
