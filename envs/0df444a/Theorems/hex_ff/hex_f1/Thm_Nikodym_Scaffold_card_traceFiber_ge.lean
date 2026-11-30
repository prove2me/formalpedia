-- Prove2me | Theorems.hex_ff.hex_f1.Thm_Nikodym_Scaffold_card_traceFiber_ge
-- name    : Nikodym.Scaffold.card_traceFiber_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:49:13.836239+00:00
-- url     : https://prove2.me/theorems/fff18ae2-6918-5cc5-be25-30812f124c7d
-- title:
--   Scaffold: card trace Fiber ge
-- statement:
--   Blueprint E01: the size of the trace fiber. If `A` satisfies the C01 bound with
--   `T = γ M` (as produced by `exists_trace_fiber`), then
--   `|A| ≥ (γ / (2 n K₀))^n / ((2 n + 1) γ) · q^(1 - 1/n)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L201-L237
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L201-L237

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
omit [CommRing R]

theorem Nikodym.Scaffold.card_traceFiber_ge (hK₀ : 0 < K₀) (hcard : Fintype.card ι = n) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hq : 2 ^ (n * 2 ^ k) ≤ q) (hγ : 0 < γ) {A : Finset R}
    (hA : (γ * Params.M n q / (Fintype.card ι * K₀)) ^ Fintype.card ι /
      ((2 * Fintype.card ι + 1) * (γ * Params.M n q)) ≤ (A.card : ℝ)) :
    (γ / (2 * n * K₀)) ^ n / ((2 * n + 1) * γ) * (q : ℝ) ^ (1 - 1 / (n : ℝ)) ≤ (A.card : ℝ) := by sorry
