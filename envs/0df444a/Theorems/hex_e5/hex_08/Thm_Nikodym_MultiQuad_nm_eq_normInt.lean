-- Prove2me | Theorems.hex_e5.hex_08.Thm_Nikodym_MultiQuad_nm_eq_normInt
-- name    : Nikodym.MultiQuad.nm_eq_normInt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:07:34.189147+00:00
-- url     : https://prove2.me/theorems/e5086976-db1b-561f-8856-ee5543682007
-- title:
--   Multi Quad: nm eq norm Int
-- statement:
--   Blueprint K05: the conjugate norm is the integer `N(x)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L78-L85
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L78-L85

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.nm_eq_normInt (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    nm r x = (normInt hr1 hsq hcop x : Order r) := by sorry
