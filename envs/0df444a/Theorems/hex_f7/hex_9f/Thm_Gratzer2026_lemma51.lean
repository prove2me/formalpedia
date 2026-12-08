-- Prove2me | Theorems.hex_f7.hex_9f.Thm_Gratzer2026_lemma51
-- name    : Gratzer2026.lemma51
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:46:26.460582+00:00
-- url     : https://prove2.me/theorems/f79f3438-13db-52d7-8aa3-0d50ee3c6ec1
-- title:
--   Lemma 5.1: deleting an element leaves a sublattice
-- statement:
--   $L-\{c\}$ is a sublattice of $L$ if and only if $c$ is neither join-reducible nor meet-reducible.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Lemma 5.1

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem lemma51 {α : Type*} [Lattice α] (c : α) :
    (∃ T : Sublattice α, (T : Set α) = {c}ᶜ) ↔ ¬ JoinReducible c ∧ ¬ MeetReducible c := by sorry

end Gratzer2026
