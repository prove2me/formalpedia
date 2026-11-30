-- Prove2me | Theorems.hex_f7.hex_12.Thm_Nikodym_MultiQuad_sum_sgn_mul_emb
-- name    : Nikodym.MultiQuad.sum_sgn_mul_emb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:53.113331+00:00
-- url     : https://prove2.me/theorems/f71227b5-ea21-49c0-a686-375449210019
-- title:
--   Multi Quad: sum sgn mul emb
-- statement:
--   Blueprint K03: the coordinate formula
--   `∑ ε, ε_T σ_ε(x) = 2 ^ m c_T(x) √r_T`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L145-L177
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L145-L177

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.sum_sgn_mul_emb (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) (T : Finset (Fin m)) :
    ∑ ε : Fin m → ℤˣ, (sgn ε T : ℝ) * emb r ε x =
      2 ^ m * ((monoBasis hr1 hsq hcop).repr x T : ℝ) * Real.sqrt (∏ j ∈ T, (r j : ℝ)) := by sorry
