-- Prove2me | Theorems.hex_e6.hex_ed.Thm_Erdos274_Step4Structure_exists_structure
-- name    : Erdos274.Step4Structure.exists_structure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:27.645569+00:00
-- url     : https://prove2.me/theorems/e6edefa7-d019-55d3-a8cf-f5ac60db0fe0
-- title:
--   Step4 Structure: exists structure
-- statement:
--   **The step-4 structure.**  For a prime `p ∣ |G|` there is `F ◁ G`, `F ≠ 1`,
--   with no nontrivial `p′`-quotient.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Structure.lean#L58-L82
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Structure.lean#L58-L82

module
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Mathlib.GroupTheory.Sylow
public import Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Structure
open CyclotomicBlock
universe u
variable {G : Type u} [Group G] [Finite G]

theorem Erdos274.Step4Structure.exists_structure {p : ℕ} [hp : Fact p.Prime] (hpG : p ∣ Nat.card G) :
    ∃ F : Subgroup G, F.Normal ∧ F ≠ ⊥ ∧ IsPResidual p F := by sorry
