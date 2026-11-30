-- Prove2me | Theorems.hex_f0.hex_b3.Thm_RamanujanNested_targetRadical_gap_geometric
-- name    : RamanujanNested.targetRadical_gap_geometric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:57.698209+00:00
-- url     : https://prove2.me/theorems/f0b35a2b-0c04-5b15-8c95-aa2143c741d4
-- title:
--   Ramanujan Nested: target Radical gap geometric
-- statement:
--   **The geometric error bound**, by induction on `d`: the gap to the exact
--   target `t` shrinks geometrically, with explicit ratio `targetCoeff t / t`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L103-L119
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L103-L119

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadical_gap_geometric {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) :
    ∀ d : ℕ, t - rollUp (fun _ => targetCoeff t) T d ≤
      (targetCoeff t / t) ^ d * (t - T) := by sorry
