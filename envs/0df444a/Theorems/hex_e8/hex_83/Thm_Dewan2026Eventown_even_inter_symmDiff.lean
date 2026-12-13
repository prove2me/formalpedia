-- Prove2me | Theorems.hex_e8.hex_83.Thm_Dewan2026Eventown_even_inter_symmDiff
-- name    : Dewan2026Eventown.even_inter_symmDiff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:27.640569+00:00
-- url     : https://prove2.me/theorems/e883a27b-f45d-5498-ba51-67556e5271e7
-- title:
--   Members meet A △ B evenly
-- statement:
--   If F is Eventown and A, B, C are in F then |C ∩ (A △ B)| is even.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Proof of the Eventown theorem

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem even_inter_symmDiff {n : ℕ} {F : Finset (Finset (Fin n))} (hF : IsEventown F)
    {A B C : Finset (Fin n)} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) :
    Even (C ∩ symmDiff A B).card := by
  sorry

end Dewan2026Eventown
