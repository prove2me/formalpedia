-- Prove2me | Theorems.hex_e5.hex_50.Thm_Dewan2026Eventown_mem_iff_of_even
-- name    : Dewan2026Eventown.mem_iff_of_even
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:40.312898+00:00
-- url     : https://prove2.me/theorems/e5509daa-d41e-5468-abb7-bd73e6ca1def
-- title:
--   The differ-by-one step
-- statement:
--   If x is in D, |C ∩ D| and |C' ∩ D| are even, and C, C' agree on D minus x, then x is in C exactly when x is in C'.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Proof of the Eventown theorem

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem mem_iff_of_even {n : ℕ} {C C' D : Finset (Fin n)} {x : Fin n} (hx : x ∈ D)
    (hC : Even (C ∩ D).card) (hC' : Even (C' ∩ D).card) (h : C ∩ D.erase x = C' ∩ D.erase x) :
    x ∈ C ↔ x ∈ C' := by
  sorry

end Dewan2026Eventown
