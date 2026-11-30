-- Prove2me | Theorems.hex_dc.hex_76.Thm_Erdos274_SevenCB_false_of_structure
-- name    : Erdos274.SevenCB.false_of_structure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:38.593835+00:00
-- url     : https://prove2.me/theorems/dc76cbc2-e0cc-502a-a39d-944d526d0b54
-- title:
--   Seven CB: false of structure
-- statement:
--   **The `p = 7` residual of step 4 does not exist**, given the step-4
--   structure.
--
--   The hypotheses are the setting only: the primes of `|G|` are at most `7`;
--   `F ◁ G` has no nontrivial `7′`-quotient; the non-universal parts have distinct
--   indices, and there is at least one.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenCB.lean#L59-L80
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenCB.lean#L59-L80

module
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
public import Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenCB
open QuotientShadow SevenJoin Chamber CyclotomicBlock ExactEight
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]

theorem Erdos274.SevenCB.false_of_structure [Finite G] [Group.IsSolvable G] [F.Normal]
    (hres : IsPResidual 7 F) (hG : ∀ p, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F))
    (hne : (nonUniv C F).Nonempty) : False := by sorry
