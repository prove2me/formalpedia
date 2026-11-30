-- Prove2me | Theorems.hex_f0.hex_95.Thm_Nikodym_Scaffold_isNikodym_univ_sdiff_ptSet
-- name    : Nikodym.Scaffold.isNikodym_univ_sdiff_ptSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:47:33.898878+00:00
-- url     : https://prove2.me/theorems/f09561a4-d1db-49d9-9dc6-539c08143a52
-- title:
--   Scaffold: is Nikodym univ sdiff pt Set
-- statement:
--   Blueprint T01 + P01: the complement `univ \ P` of the product set is a Nikodym set in
--   `F ^ (k + 1)` (for `k ≥ 1`, i.e. `h = k + 1 ≥ 2`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L591-L602
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L591-L602

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ} [DecidableEq F]

theorem Nikodym.Scaffold.isNikodym_univ_sdiff_ptSet (S : Scaffold b σ φ K₀ K₁) (hk : 1 ≤ k)
    (hn : Fintype.card ι = n) (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) (hγ : γ = 1 / 10) {s : ℤ} {A : Finset R}
    (hA : A ⊆ S.boxFinset (γ * Params.M n q)) (hAs : ∀ a ∈ A, trace σ a = s)
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ)
    (hBc : ∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w') :
    IsNikodym (Finset.univ \ ptSet φ n q k A B) := by sorry
