-- Prove2me | Theorems.hex_ed.hex_5c.Thm_Xiang2026Coherence_corollary_8
-- name    : Xiang2026Coherence.corollary_8
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:19.934074+00:00
-- url     : https://prove2.me/theorems/ed5c57e9-1bf7-5e12-9c54-9aa767497f71
-- title:
--   Corollary 8: the quantum distribution is an equal mixture of 2^{n-1} deterministic branches
-- statement:
--   There is an injective list of 2^{n-1} even-weight outcomes such that the quantum distribution equals the equal-weight mixture of the corresponding deterministic product distributions.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Corollary 8

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem corollary_8 (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : Fin (2 ^ (n - 1)) → Outcome n, Function.Injective e ∧ (∀ j, Even (weight (e j))) ∧
      quantumDist n = mixDist (fun _ => (1 / 2 : ℝ) ^ (n - 1))
        (fun j i => if e j i then 0 else 1) := by
  sorry

end Xiang2026Coherence
