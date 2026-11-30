-- Prove2me | Theorems.hex_f3.hex_1c.Thm_Erdos274_HallRestriction_relIndex_eq_index_of_hall
-- name    : Erdos274.HallRestriction.relIndex_eq_index_of_hall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:11:27.797417+00:00
-- url     : https://prove2.me/theorems/f31ce1ad-6f30-5c2e-b6c1-2f098581c622
-- title:
--   Hall Restriction: rel Index eq index of hall
-- statement:
--   **Lemma H (1)**, arithmetic core, in Hall generality.  If `|K|` is coprime
--   to `[G:K]` and `[G:K] ∣ |X|`, then `[K : K ⊓ X] = [G : X]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L64-L115
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/HallRestriction.lean#L64-L115

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]

theorem Erdos274.HallRestriction.relIndex_eq_index_of_hall [Finite G] {K X : Subgroup G}
    (hcop : Nat.Coprime (Nat.card K) K.index) (hdvd : K.index ∣ Nat.card X) :
    X.relIndex K = X.index := by sorry
