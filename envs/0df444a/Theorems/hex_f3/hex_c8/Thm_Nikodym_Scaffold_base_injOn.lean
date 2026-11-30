-- Prove2me | Theorems.hex_f3.hex_c8.Thm_Nikodym_Scaffold_base_injOn
-- name    : Nikodym.Scaffold.base_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:15.365502+00:00
-- url     : https://prove2.me/theorems/f3c83b98-4cb3-5f3a-a15c-356a12c12637
-- title:
--   Scaffold: base inj On
-- statement:
--   Blueprint C02: the base map `b(w) = ∑ j, Dⱼ wⱼ` is injective on the digit space whenever
--   `2 ρ √n < 1` (D01 with `θ = 2ρ`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L399-L401
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean#L399-L401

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

theorem Nikodym.Scaffold.base_injOn (S : Scaffold b σ φ K₀ K₁) (hρ' : 2 * ρ * Real.sqrt (Fintype.card ι) < 1)
    (hq : 1 ≤ q) : Set.InjOn (base n q k) (digitSpace S n q k ρ : Set (Fin k → R)) := by sorry
