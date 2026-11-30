-- Prove2me | Theorems.hex_fe.hex_93.Thm_GrothendieckBessel_besselGram_quadratic_eq_norm_sq
-- name    : GrothendieckBessel.besselGram_quadratic_eq_norm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:51:28.290541+00:00
-- url     : https://prove2.me/theorems/fe93bfb5-cc4d-4e00-927b-a34d2cec916e
-- title:
--   Grothendieck Bessel: bessel Gram quadratic eq norm sq
-- statement:
--   The finite Gram quadratic form is the squared norm of the vector sum.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/AbstractBessel.lean#L30-L46
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/AbstractBessel.lean#L30-L46

import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Definitions.hex_a5.hex_a7.Def_Lean_Code_AbstractBessel
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate
open GrothendieckBessel
universe u

theorem GrothendieckBessel.besselGram_quadratic_eq_norm_sq
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) (F : Finset ℕ) (c : ℕ → ℂ) :
    (F.sum (fun j => F.sum (fun k =>
      c j * star (c k) * besselGram x j k))).re =
      ‖F.sum (fun j => c j • x j)‖ ^ 2 := by sorry
