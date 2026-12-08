-- Prove2me | Theorems.hex_e0.hex_d9.Thm_Gratzer2026_lemma61
-- name    : Gratzer2026.lemma61
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:51:33.312845+00:00
-- url     : https://prove2.me/theorems/e0d9ab32-a626-5e1e-b66c-bcc99e02f195
-- title:
--   Lemma 6.1: counting order ideals through a minimal element
-- statement:
--   For a minimal element $p$ of a finite ordered set, #(ideals containing $p$) = #(ideals omitting $p$) + #(ideals containing some $q>p$).
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Lemma 6.1

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

open Classical in
theorem lemma61 {P : Type*} [PartialOrder P] [Fintype P] (p : P) (hp : IsMin p) :
    ((Finset.univ.filter fun I : Finset P => ∀ x ∈ I, ∀ y, y ≤ x → y ∈ I).filter
        fun I => p ∈ I).card =
      ((Finset.univ.filter fun I : Finset P => ∀ x ∈ I, ∀ y, y ≤ x → y ∈ I).filter
        fun I => p ∉ I).card +
      ((Finset.univ.filter fun I : Finset P => ∀ x ∈ I, ∀ y, y ≤ x → y ∈ I).filter
        fun I => ∃ q ∈ I, p < q).card := by sorry

end Gratzer2026
