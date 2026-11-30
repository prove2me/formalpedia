-- Prove2me | Theorems.hex_f5.hex_0a.Thm_Erdos274_DivisorWeight_W_up_heads
-- name    : Erdos274.DivisorWeight.W_up_heads
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:10.073182+00:00
-- url     : https://prove2.me/theorems/f50a45ff-c368-413b-9801-b7359f8d6b2f
-- title:
--   Divisor Weight: W up heads
-- statement:
--   **Lemma O, untruncated.**  `W(up v(H)) = Π·μ(D({n/h}))/n`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L408-L425
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L408-L425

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
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi

theorem Erdos274.DivisorWeight.W_up_heads {n : ℕ} (hn : Smooth q n) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n) :
    W (ratio q) (up (H.image (vec q) : Set (ι → ℕ))) =
      (PiN q : ℝ≥0∞) * (divisorMass (H.image (n / ·)) : ℝ≥0∞) / n := by sorry
