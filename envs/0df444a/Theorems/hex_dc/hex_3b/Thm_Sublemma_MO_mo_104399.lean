-- Prove2me | Theorems.hex_dc.hex_3b.Thm_Sublemma_MO_mo_104399
-- name    : Sublemma.MO.mo_104399
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:16.907628+00:00
-- url     : https://prove2.me/theorems/dc3b7206-2d22-5a8f-9771-603f1e4b7cc8
-- title:
--   Euler's divergent series in `ℚ_p`
-- statement:
--   # Euler's divergent series in `ℚ_p`
--
--   The question considers `∑_{n ≥ 0} (-1)^n n!` and recalls that for every prime `p` this series
--   converges in `ℚ_p`, with sum `s_p ∈ ℚ_p`.
--
--   This file formalizes exactly that recalled fact: for every prime `p` the series
--   `∑ (-1)^n n!` has a sum in `ℚ_[p]` (as an unconditional `HasSum`, which in the non-archimedean
--   setting is equivalent to convergence of the partial sums). The question's actual ask (a relation
--   between the numbers `s_p` for different `p` and the real Borel sum `s_∞`) is not formalized.
--
--   Source: https://mathoverflow.net/questions/104399
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/104399

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_104399 : ∀ (p : ℕ) [Fact p.Prime],
    ∃ s : ℚ_[p], HasSum (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) s := by sorry
end Sublemma.MO
