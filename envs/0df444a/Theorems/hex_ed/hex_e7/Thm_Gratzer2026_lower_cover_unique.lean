-- Prove2me | Theorems.hex_ed.hex_e7.Thm_Gratzer2026_lower_cover_unique
-- name    : Gratzer2026.lower_cover_unique
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:46:57.325417+00:00
-- url     : https://prove2.me/theorems/ede7ea27-602c-5b46-8429-b2024c060f76
-- title:
--   Lemma 4.1: unique lower cover
-- statement:
--   If $c$ is not join-reducible and $a\prec c$, $a'\prec c$, then $a=a'$.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Proof of Lemma 4.1

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem lower_cover_unique {α : Type*} [Lattice α] {c a a' : α} (hT : ¬ JoinReducible c)
    (ha : a ⋖ c) (ha' : a' ⋖ c) : a = a' := by sorry

end Gratzer2026
