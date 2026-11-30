-- Prove2me | Theorems.hex_e0.hex_6f.Thm_DegreeChoosability_degree_choosable_iff_blocks
-- name    : DegreeChoosability.degree_choosable_iff_blocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:39:10.883115+00:00
-- url     : https://prove2.me/theorems/e06f1868-ec41-5581-93c2-6d35fa4952c8
-- title:
--   Degree Choosability: degree choosable iff blocks
-- statement:
--   **Erdős–Rubin–Taylor (1979), Borodin (1977), block form.** A finite connected graph is
--   degree-choosable if and only if some block of it is neither complete nor an odd cycle.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L115-L121
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L115-L121

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_a0.hex_4d.Thm_GraphBlocks_degree_choosable_iff_blocks

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open DegreeChoosability
open GraphBlocks
variable {V : Type*} [Fintype V]

theorem DegreeChoosability.degree_choosable_iff_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) :
    (∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) →
        ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) ↔
      ∃ B : Set V, IsBlock G B ∧ ¬ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce B ≃g cycleGraph n) := by sorry
