-- Prove2me | Theorems.hex_eb.hex_b6.Thm_Erdos274_DivisorWeight_W_eq_sum_fib
-- name    : Erdos274.DivisorWeight.W_eq_sum_fib
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:47.105657+00:00
-- url     : https://prove2.me/theorems/ebb604d5-a9c9-508a-96d4-751e79aa8c34
-- title:
--   Divisor Weight: W eq sum fib
-- statement:
--   **The fibres partition `ℕ^ι`**, one for each divisor of `n`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L283-L293
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L283-L293

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi

theorem Erdos274.DivisorWeight.W_eq_sum_fib {n : ℕ} (hn : Smooth q n) (r : ι → ℝ≥0∞) (S : Set (ι → ℕ)) :
    W r S = ∑ e ∈ n.divisors, W r (S ∩ fib (vec q n) (vec q e)) := by sorry
