-- Prove2me | Theorems.hex_f8.hex_3d.Thm_Sublemma_MO_mo_223803
-- name    : Sublemma.MO.mo_223803
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:08.053556+00:00
-- url     : https://prove2.me/theorems/f83d3b69-b767-5bef-a286-a7ab4951749e
-- title:
--   Mirimanoff's relation between `f_{p-1}` and `f_{p-2}` modulo `p`
-- statement:
--   # Mirimanoff's relation between `f_{p-1}` and `f_{p-2}` modulo `p`
--
--   For a prime `p ≥ 5` the `i`-th Mirimanoff polynomial is `f_i(X) = ∑_{k=1}^{p-1} k^{i-1} X^k`.
--   The question recalls Mirimanoff's congruence
--   `f_{p-1}(X)^2 ≡ -2 X^p f_{p-2}(X) - 2 (1 - X^p) f_{p-2}(1 - X) (mod p)`.
--
--   This statement formalizes only this recalled congruence, and only for the finitely many primes
--   `p ∈ {5, 7, 11, 13}`, as an equality in `(ZMod p)[X]`. The general-`p` statement, the cubic
--   relation with the Bernoulli number `B_{p-3}` found by the asker, and the open question at the end
--   are not formalized.
--
--   Source: https://mathoverflow.net/questions/223803
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/223803

import Mathlib
import Definitions.hex_fb.hex_a1.Def_Sublemma_Rem_mo_223803

set_option autoImplicit false

open Problem
open Polynomial

namespace Sublemma.MO
theorem mo_223803 : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), MirRel p := by sorry
end Sublemma.MO
