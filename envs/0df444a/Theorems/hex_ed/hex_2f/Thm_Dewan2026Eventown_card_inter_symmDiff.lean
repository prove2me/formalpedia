-- Prove2me | Theorems.hex_ed.hex_2f.Thm_Dewan2026Eventown_card_inter_symmDiff
-- name    : Dewan2026Eventown.card_inter_symmDiff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:04.830415+00:00
-- url     : https://prove2.me/theorems/ed2f3321-1af9-5806-8616-51e0e20630d2
-- title:
--   |C ∩ (A △ B)| = |C ∩ A| + |C ∩ B| - 2|C ∩ A ∩ B|
-- statement:
--   For all A, B, C, |C ∩ (A △ B)| + 2|C ∩ A ∩ B| = |C ∩ A| + |C ∩ B|.
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Proof of the Eventown theorem, displayed identity

import Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
import Mathlib

namespace Dewan2026Eventown

open Finset

theorem card_inter_symmDiff {n : ℕ} (A B C : Finset (Fin n)) :
    (C ∩ symmDiff A B).card + 2 * (C ∩ A ∩ B).card = (C ∩ A).card + (C ∩ B).card := by
  sorry

end Dewan2026Eventown
