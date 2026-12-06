-- Prove2me | Theorems.hex_ef.hex_c8.Thm_P07ContractionShearAB01
-- name    : P07ContractionShearAB01
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T17:12:04.229068+00:00
-- url     : https://prove2.me/theorems/efc8a9a6-75f4-5be7-ab5d-38e4fd374840
-- title:
--   Contraction commutes with the P07 elementary shears in anchor coordinates 0 and 1
-- statement:
--   Let $A=\{0,1,2,3\}$ and let $g$ be a coefficient function over $\mathbb F_2$ on subsets of eight variables. For an elementary shear with $a\in\{0,1\}$, $b\notin A$ and $c\in\mathbb F_2$, coefficient contraction intertwines the induced four-form, vector and support-coordinate shears. The equality holds on every support, hence in particular on cubic supports. This is a component of the normalization-invariance proof, not the full rank-spectrum result.
-- source:
--   Explicit formalization of the P07 shear-normalization step; background https://prove2.me/theorems/d47ba496-5344-5e77-8941-2cce36cea1c5

import Definitions.hex_a2.hex_fd.Def_P07ContractionShear

theorem P07ContractionShearAB01 (g : P07FourForm.Normalize.Support → ZMod 2) (x : Fin 8 → ZMod 2)
    (s : P07FourForm.Normalize.Support) (a b : Fin 8) (c : ZMod 2)
    (ha : a = 0 ∨ a = 1) (hb : b ∉ P07FourForm.Normalize.A) :
    P07FourForm.Normalize.contractionCoeffs (P07FourForm.Normalize.shear g a b c) x s =
      P07FourForm.Normalize.shear
        (P07FourForm.Normalize.contractionCoeffs g (P07FourForm.Normalize.vectorShear x a b c)) a b c s := by sorry
