-- Prove2me | Theorems.hex_f9.hex_74.Thm_Erdos274_GeometricShadow_mem_upSet_heads
-- name    : Erdos274.GeometricShadow.mem_upSet_heads
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:07:41.603049+00:00
-- url     : https://prove2.me/theorems/f97436ce-887e-4b5c-94a2-4750051f1a35
-- title:
--   Geometric Shadow: mem up Set heads
-- statement:
--   The event in head form: with `sⱼ = r / hⱼ`, the event `Z ∈ U` is
--   `∃ j, hⱼ · d ∣ r`, manifestly the upward closure of the `v(hⱼ)`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/GeometricShadow/UpSet.lean#L57-L66
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/GeometricShadow/UpSet.lean#L57-L66

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.NumberTheory.Divisors
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.GeometricShadow
open Finset

theorem Erdos274.GeometricShadow.mem_upSet_heads {r d : ℕ} {H : Finset ℕ} (hr : r ≠ 0) (hH : ∀ h ∈ H, h ∣ r) :
    d ∈ upSet r (H.image fun h ↦ r / h) ↔ d ∣ r ∧ ∃ h ∈ H, h * d ∣ r := by sorry
