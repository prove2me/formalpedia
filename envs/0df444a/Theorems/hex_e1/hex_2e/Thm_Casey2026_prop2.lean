-- Prove2me | Theorems.hex_e1.hex_2e.Thm_Casey2026_prop2
-- name    : Casey2026.prop2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:52:50.640005+00:00
-- url     : https://prove2.me/theorems/e12e5a69-f70c-50ae-9937-88de3d6a57d6
-- title:
--   Proposition 2: a single swap gains at least $((k+1)q-n)/k$ in PAV score
-- statement:
--   For $k\ge1$, $|W|=k$, $c^+\notin W$ and $q=\mathrm{PAV}(W\cup\{c^+\})-\mathrm{PAV}(W)$, some $c^-\in W$ has $\mathrm{PAV}(W\cup\{c^+\}\setminus\{c^-\})\ge\mathrm{PAV}(W)+((k+1)q-n)/k$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Proposition 2, first claim

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem prop2 {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} {cp : C} (hk : 1 ≤ E.k)
    (hW : W.card = E.k) (hcp : cp ∉ W) :
    ∃ cm ∈ W, PAV E W +
        (((E.k : ℚ) + 1) * (PAV E (insert cp W) - PAV E W) - Fintype.card V) / E.k
      ≤ PAV E ((insert cp W).erase cm) := by sorry

end Casey2026
