-- Prove2me | Theorems.hex_f4.hex_1e.Thm_Erdos274_DivisorWeight_coe_one_sub_ratioN
-- name    : Erdos274.DivisorWeight.coe_one_sub_ratioN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:18:57.587902+00:00
-- url     : https://prove2.me/theorems/f41e9cef-dbd3-56fe-911c-4629b0829aee
-- title:
--   Divisor Weight: coe one sub ratio N
-- statement:
--   The Divisor Weight construction uses the coe one sub ratio N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L98-L101
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/DivisorWeight.lean#L98-L101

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

theorem Erdos274.DivisorWeight.coe_one_sub_ratioN (hq : ∀ i, (q i).Prime) (i : ι) :
    ((1 - ratioN q i : ℝ≥0) : ℝ) = 1 - (q i : ℝ)⁻¹ := by sorry
