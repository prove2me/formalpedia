-- Prove2me | Theorems.hex_f4.hex_2d.Thm_Nikodym_Scaffold_digitMap_injOn
-- name    : Nikodym.Scaffold.digitMap_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:53.874228+00:00
-- url     : https://prove2.me/theorems/f42d006b-a3cd-41d0-8378-61000c26e059
-- title:
--   Scaffold: digit Map inj On
-- statement:
--   Blueprint D01: the digit map `w ↦ ∑ i, D Q i * w i` is injective on `∏ i, box (ρ * Q i)`
--   whenever `2 ρ √n < 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L215-L227
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L215-L227

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.digitMap_injOn (h : Scaffold b σ φ K₀ K₁) {ρ : ℝ}
    (hρ : 2 * ρ * Real.sqrt (Fintype.card ι) < 1) {k : ℕ} (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) :
    Set.InjOn (fun w : Fin k → R ↦ ∑ i, (D Q i : R) * w i)
      {w | ∀ i, w i ∈ box σ (ρ * Q i)} := by sorry
