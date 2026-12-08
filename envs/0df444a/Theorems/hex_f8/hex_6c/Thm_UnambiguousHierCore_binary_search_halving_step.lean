-- Prove2me | Theorems.hex_f8.hex_6c.Thm_UnambiguousHierCore_binary_search_halving_step
-- name    : UnambiguousHierCore.binary_search_halving_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:03:53.261205+00:00
-- url     : https://prove2.me/theorems/f86c3f79-c314-52f2-a9d1-de5abd99bb8e
-- title:
--   Binary search halving step: Exact k-step binary search step: given target v in [lo, lo + 2^(k+1)),
-- statement:
--   Exact k-step binary search step: given target v in [lo, lo + 2^(k+1)),
--       testing whether v >= lo + 2^k halves the window to width 2^k!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UnambiguousHierCore.binary_search_halving_step` from `lean/UnambiguousHierCore.lean` (`ARR-2026-68VR3XCP679YZVAR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact Combinatorial Certificates for Input-Oblivious Unambiguous Hierarchies, Krentel Lex-Max OGTD Collapse, and Single-Query Promise Eliminatio", AIRR.SCIENCE record ARR-2026-68VR3XCP679YZVAR, https://airr.science/papers/ARR-2026-68VR3XCP679YZVAR/ (DOI: 10.5281/zenodo.24646501) â€” lean/UnambiguousHierCore.lean#L40-L52

import Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR

open UnambiguousHierCore

theorem UnambiguousHierCore.binary_search_halving_step (k lo v : Nat)
    (hlo : lo ≤ v) (hhi : v < lo + 2 ^ (k + 1)) :
    let mid := lo + 2 ^ k
    (v < mid ∧ lo ≤ v ∧ v < lo + 2 ^ k) ∨
    (mid ≤ v ∧ mid ≤ v ∧ v < mid + 2 ^ k) := by sorry
