-- Prove2me | Theorems.hex_db.hex_e8.Thm_Nikodym_Scaffold_injOn_of_box
-- name    : Nikodym.Scaffold.injOn_of_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:54.777349+00:00
-- url     : https://prove2.me/theorems/dbe83457-6a65-4391-82da-5f12e7d578ca
-- title:
--   Scaffold: inj On of box
-- statement:
--   Blueprint T01a: `φ` is injective on any `Finset` contained in a box of radius `T` with
--   `2 T < M`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L184-L188
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L184-L188

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q : ℕ}

theorem Nikodym.Scaffold.injOn_of_box (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : 2 * T < Params.M n q)
    {A : Finset R} (hA : A ⊆ S.boxFinset T) : Set.InjOn φ ↑A := by sorry
