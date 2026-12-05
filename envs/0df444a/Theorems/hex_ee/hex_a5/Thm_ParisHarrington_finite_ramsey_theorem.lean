-- Prove2me | Theorems.hex_ee.hex_a5.Thm_ParisHarrington_finite_ramsey_theorem
-- name    : ParisHarrington.finite_ramsey_theorem
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T10:52:49.24607+00:00
-- url     : https://prove2.me/theorems/eea56dcf-173a-57a6-a391-bfc876b9cdc3
-- title:
--   The classical finite Ramsey theorem (the unstrengthened baseline)
-- statement:
--   # Milestone 3 — the classical (unstrengthened) finite Ramsey theorem
--
--   **Statement.**
--   `ParisHarrington.finite_ramsey_theorem : ∀ n k m : ℕ, 0 < n → 0 < k → n ≤ m → ∃ N : ℕ, ∀ c : Coloring n k N, ∃ H : Finset (Fin N), m ≤ H.card ∧ HomogeneousOn c H`
--
--   Verbatim (MathWorld):
--
--   > "The Paris-Harrington theorem is a strengthening of the finite Ramsey's theorem by
--   > requiring that the homogeneous set be large enough…"
--
--   This milestone states the *unstrengthened* baseline being strengthened: for all
--   $n, k, m$ (with $n, k \ge 1$, $n \le m$) there is an $N$ such that every
--   $k$-coloring of the $n$-element subsets of $\{0,\dots,N-1\}$ has a homogeneous set of
--   at least $m$ elements — with **no** relative-largeness requirement.  Unlike the
--   strengthened version, this statement is provable in first-order Peano arithmetic
--   indeed already in primitive recursive arithmetic via the usual finite Ramsey
--   argument — which is precisely why the strengthening is where the incompleteness
--   lives.
--
--   **Proof strategy (known; proof-sketch).**  Mathlib's `SimpleGraph` Ramsey theory
--   (`Ramsey` / `Rel` homogeneous-set machinery, e.g. `SimpleGraph.exists_homogeneous_subgraph`
--   and the finite Ramsey theorem `RelHom`-based results) reduces the statement to the
--   complete graph/`Finset` coloring form.  Concretely:
--
--   1. A `k`-coloring of $n$-element subsets of `Fin N` is, up to currying, a coloring
--      of $K_N$'s $n$-cliques; Mathlib's Ramsey development (`Ramsey.exists_homogeneous`
--      for hypergraph colorings on finsets) gives, for each $n, k, m$, an $N$ with a
--      homogeneous $m$-set.
--   2. The canonical proof is the Erdős–Szekeres/Ramsey doubling recursion
--      $R_k(n, m) \le R_{k-1}(n, R_k(n, m-1)) + \dots$: pin one vertex $v$, color its
--      $(n-1)$-subsets by the induced color, find a large homogeneous set among the
--      neighbors by induction on $k$, and prepend $v$.  Any of these routes yields the
--      existential $N$; only the statement (not the bound) is needed.
--   3. In Lean, transplant the homogeneous set from Mathlib's formulation (colorings of
--      `Finset (Fin N)` with `s.card = n`) into our `HomogeneousOn c H` via the subtype
--      coercion — the definitions match by construction.
-- source:
--   MathWorld: "The Paris-Harrington theorem is a strengthening of the finite Ramsey's theorem by requiring that the homogeneous set be large enough" — this milestone states the theorem being strengthened

import Definitions.hex_6c.hex_b2.Def_ph_core

/-!
# Milestone 3 (known): the classical (unstrengthened) finite Ramsey theorem

MathWorld: "The Paris-Harrington theorem is a strengthening of the finite Ramsey's
theorem by requiring that the homogeneous set be large enough."  The classical finite
Ramsey theorem drops the largeness requirement: for all `n, k, m` (with `n, k > 0`)
there is an `N` such that every `k`-coloring of the `n`-element subsets of
`{0, …, N-1}` admits a homogeneous set of size at least `m` — with **no** requirement
that the homogeneous set be relatively large (i.e. of size at least its least element).
This is the statement that Paris and Harrington strengthened, and unlike the
strengthened version it is provable in first-order Peano arithmetic (it follows, e.g.,
from the Erdős–Szekeres / Ramsey 1930 finite argument formalized in Mathlib's
`Ramsey` development).
-/

namespace ParisHarrington

/-- **M3 (known).**  The classical finite Ramsey theorem: every `k`-coloring of the
`n`-element subsets of an `N`-element initial segment admits a homogeneous set of
cardinality at least `m`.  This is the unstrengthened baseline that the
Paris-Harrington principle strengthens by the relative-largeness requirement
(`RelativelyLarge`). -/
theorem finite_ramsey_theorem :
    ∀ n k m : ℕ, 0 < n → 0 < k → n ≤ m →
      ∃ N : ℕ, ∀ c : Coloring n k N, ∃ H : Finset (Fin N),
        m ≤ H.card ∧ HomogeneousOn c H := by
  sorry

end ParisHarrington
