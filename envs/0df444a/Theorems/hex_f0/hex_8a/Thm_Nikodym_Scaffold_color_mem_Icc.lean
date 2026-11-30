-- Prove2me | Theorems.hex_f0.hex_8a.Thm_Nikodym_Scaffold_color_mem_Icc
-- name    : Nikodym.Scaffold.color_mem_Icc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:36:20.215296+00:00
-- url     : https://prove2.me/theorems/f08ac1f9-36dd-5c24-a969-12d265168192
-- title:
--   Scaffold: color mem Icc
-- statement:
--   Blueprint C02 (colors): under `n ρ² (k+1)² ≤ 1`, for `w ∈ W` the color satisfies
--   `0 ≤ c(w)ᵢ ≤ D_{i+2} ^ 2`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L297-L328
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L297-L328

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}

theorem Nikodym.Scaffold.color_mem_Icc (S : Scaffold b σ φ K₀ K₁) (hq : 1 ≤ q) (hρ : 0 ≤ ρ)
    (hρ2 : Fintype.card ι * ρ ^ 2 * (k + 1) ^ 2 ≤ 1) {w : Fin k → R}
    (hw : w ∈ digitSpace S n q k ρ) (i : Fin k) :
    color σ n q k w i ∈ Finset.Icc 0 ((Params.D n q (i.val + 2) : ℤ) ^ 2) := by sorry
