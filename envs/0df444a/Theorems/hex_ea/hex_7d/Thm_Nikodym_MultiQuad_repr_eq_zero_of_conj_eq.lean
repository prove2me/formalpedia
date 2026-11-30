-- Prove2me | Theorems.hex_ea.hex_7d.Thm_Nikodym_MultiQuad_repr_eq_zero_of_conj_eq
-- name    : Nikodym.MultiQuad.repr_eq_zero_of_conj_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:20:04.117829+00:00
-- url     : https://prove2.me/theorems/ea7dbc04-cbc9-58e0-b428-891bc8ab7233
-- title:
--   Multi Quad: repr eq zero of conj eq
-- statement:
--   Blueprint K05: an element fixed by all conjugations has no non-constant coordinates.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L45-L69
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L45-L69

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.repr_eq_zero_of_conj_eq (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {y : Order r}
    (hy : ∀ δ, conj r δ y = y) {S : Finset (Fin m)} (hS : S ≠ ∅) :
    (monoBasis hr1 hsq hcop).repr y S = 0 := by sorry
