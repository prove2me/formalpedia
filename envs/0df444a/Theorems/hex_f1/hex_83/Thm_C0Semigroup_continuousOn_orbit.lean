-- Prove2me | Theorems.hex_f1.hex_83.Thm_C0Semigroup_continuousOn_orbit
-- name    : C0Semigroup.continuousOn_orbit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:30.074608+00:00
-- url     : https://prove2.me/theorems/f1833be6-0a0d-50a2-ab49-8bfef61cc439
-- title:
--   C0 Semigroup: continuous On orbit
-- statement:
--   **Proposition 1.2** (`prop:pazy-semigroup-solution-continuous`). For every `y`,
--   `t ↦ T t y` is continuous on `ℝ₊ = [0, ∞)`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L146-L191
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L146-L191

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
set_option autoImplicit true
@[expose] public section
public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
open C0Semigroup
variable (S : C0Semigroup 𝕜 X)

theorem C0Semigroup.continuousOn_orbit [CompleteSpace X] (y : X) :
    ContinuousOn (fun t => S.T t y) (Set.Ici 0) := by sorry
