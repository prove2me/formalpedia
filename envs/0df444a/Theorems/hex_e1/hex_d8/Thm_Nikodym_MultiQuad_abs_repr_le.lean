-- Prove2me | Theorems.hex_e1.hex_d8.Thm_Nikodym_MultiQuad_abs_repr_le
-- name    : Nikodym.MultiQuad.abs_repr_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:15:25.499365+00:00
-- url     : https://prove2.me/theorems/e1d8a616-9c00-57ba-af1d-65ce5b2da651
-- title:
--   Multi Quad: abs repr le
-- statement:
--   Blueprint K03: the coordinate bound with `K₁ = 1`: if `|σ_ε(x)| ≤ T` for all `ε`, then
--   every coordinate of `x` in the monomial basis is bounded by `T`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L208-L230
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L208-L230

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.abs_repr_le (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {x : Order r} {T : ℝ}
    (hx : ∀ ε, |emb r ε x| ≤ T) (S : Finset (Fin m)) :
    |((monoBasis hr1 hsq hcop).repr x S : ℝ)| ≤ T := by sorry
