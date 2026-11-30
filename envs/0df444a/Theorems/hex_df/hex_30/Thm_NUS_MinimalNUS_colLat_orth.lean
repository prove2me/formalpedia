-- Prove2me | Theorems.hex_df.hex_30.Thm_NUS_MinimalNUS_colLat_orth
-- name    : NUS.MinimalNUS.colLat_orth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:47.059798+00:00
-- url     : https://prove2.me/theorems/df308dbd-4ff9-417d-80f4-bde3d70dacc9
-- title:
--   Minimal NUS: col Lat orth
-- statement:
--   Every vector of the collision lattice is orthogonal, mod `p`, to both the all-ones
--   vector and the label vector `a`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L340-L352
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L340-L352

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.colLat_orth (P : S.Pairing) {y : Fin n → ℤ} (hy : y ∈ S.colLat P) :
    (modp p y) ⬝ᵥ (fun _ => (1 : ZMod p)) = 0 ∧ (modp p y) ⬝ᵥ (fun i => S.a i) = 0 := by sorry
