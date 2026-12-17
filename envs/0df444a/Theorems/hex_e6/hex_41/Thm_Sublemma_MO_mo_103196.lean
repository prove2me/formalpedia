-- Prove2me | Theorems.hex_e6.hex_41.Thm_Sublemma_MO_mo_103196
-- name    : Sublemma.MO.mo_103196
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:34:39.26187+00:00
-- url     : https://prove2.me/theorems/e6418fde-2970-5a98-931c-a760fdf1299f
-- title:
--   A pair of binary polynomials whose Hamming weights drop after multiplication by `x + 1`
-- statement:
--   # A pair of binary polynomials whose Hamming weights drop after multiplication by `x + 1`
--
--   Source: https://mathoverflow.net/questions/103196
--
--   The question asks for (a description of) polynomials `f, g` such that for every nonzero
--   polynomial `p`, `|fp| + |gp| >= |f| + |g|`, where `|q|` is the number of nonzero monomials of
--   `q` (its Hamming weight), mainly over `F_2`. In the question the author states:
--
--     Here is example which violate this property:
--     `f = x^N + x^3 + x^2 + x + 1`; `g = x^N + x^4 + x^3 + x^2 + x + 1`, `N >= 6`;
--     `p(x) = x + 1` will give contradiction.
--
--   `main` formalizes this explicit claim of the question: for every `N >= 6`, over `F_2` the
--   polynomial `p = x + 1` is nonzero and `|fp| + |gp| < |f| + |g|`, so this pair `(f, g)` does not
--   have the property. A disproof would exhibit some `N >= 6` for which this inequality fails.
--
--   Formalization notes:
--   * The field is `ZMod 2` (that is `F_2`), the case the question focuses on and the one in which
--     the example is stated.
--   * The Hamming weight `|q|` (number of nonzero monomials) is `q.support.card`.
--   * `N` ranges over all natural numbers with `6 <= N`, as in the question.
--   * Only this explicit claim of the question is formalized; the request to describe all good
--     pairs `(f, g)` is not a precise statement.
-- source:
--   https://mathoverflow.net/questions/103196

import Mathlib
import Definitions.hex_69.hex_17.Def_Sublemma_Rem_mo_103196

set_option autoImplicit false

open Problem
open Polynomial

namespace Sublemma.MO
theorem mo_103196 : ∀ N : ℕ, 6 ≤ N →
    (X + 1 : (ZMod 2)[X]) ≠ 0 ∧
    weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N) := by sorry
end Sublemma.MO
