-- Prove2me | Theorems.hex_f7.hex_25.Thm_NUS_MinimalNUS_rho_cast_dot
-- name    : NUS.MinimalNUS.rho_cast_dot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:15:06.256578+00:00
-- url     : https://prove2.me/theorems/f725f44d-a43b-418e-80eb-74c784317686
-- title:
--   Minimal NUS: rho cast dot
-- statement:
--   `⟨ρ_t, x⟩ = (x_i + x_j) − (x_{i'} + x_{j'})` where `μ(t) = {i',j'}`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L146-L153
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L146-L153

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.rho_cast_dot {R : Type*} [CommRing R] (P : S.Pairing) (t : Sym2 (Fin n))
    (x : Fin n → R) :
    (fun k => ((S.rho P t k : ℤ) : R)) ⬝ᵥ x = pairSum x t - pairSum x (P.μ t) := by sorry
