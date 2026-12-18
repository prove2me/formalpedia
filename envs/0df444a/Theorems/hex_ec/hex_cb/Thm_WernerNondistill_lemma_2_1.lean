-- Prove2me | Theorems.hex_ec.hex_cb.Thm_WernerNondistill_lemma_2_1
-- name    : WernerNondistill.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:15.956884+00:00
-- url     : https://prove2.me/theorems/eccbff66-b282-529b-b2e4-2044d619afdd
-- title:
--   Lemma 2.1 — rank-two duality $\|X\|_{(2),2}=\max_{\mathrm{rank}Z\le2,\|Z\|_2=1}|\langle Z,X\rangle_{HS}|$
-- statement:
--   For every finite-dimensional complex $H$ with $\dim H\ge1$ and every $X\in L(H)$,
--   $$\sqrt{s_1(X)^2+s_2(X)^2}=\max_{\mathrm{rank}Z\le2,\ \|Z\|_2=1}|\langle Z,X\rangle_{HS}|,$$
--   i.e. the value is attained and is an upper bound of $|\mathrm{Tr}(Z^*X)|$ over all $Z$ of rank at most two with $\|Z\|_2=1$.
--
--   Differences from the source:
--   - encoding: every X ∈ L(H) → H a nonempty finite index type; reason: for dim H = 0 the maximum is over an empty set and is undefined; only that degenerate case is excluded
--   - encoding: max → IsGreatest of the value set; s1, s2 from the sorted eigenvalues of X*X; reason: Lean convention; same value
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Lemma 2.1, p. 4

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Lemma 2.1, p. 4: "(Rank-two duality). For every `X ∈ L(H)`,
`‖X‖_(2),2 = max_{rank Z ≤ 2, ‖Z‖₂ = 1} |⟨Z, X⟩_HS|` (14)."

`H` is a nonempty finite index type (for `dim H = 0` the maximum is over an empty set).
-/

open Matrix

namespace WernerNondistill

/-- **Lemma 2.1** (rank-two duality). For every `X ∈ L(H)`, `dim H ≥ 1`, the Ky Fan two-norm
`‖X‖_(2),2 = √(s1(X)² + s2(X)²)` is the maximum of `|⟨Z, X⟩_HS|` over `Z` with `rank Z ≤ 2` and
`‖Z‖₂ = 1`. -/
theorem lemma_2_1 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι ℂ) :
    IsGreatest {r : ℝ | ∃ Z : Matrix ι ι ℂ, Z.rank ≤ 2 ∧ frobSq Z = 1 ∧ r = ‖hsInner Z X‖}
      (kyFan2 X) := by sorry

end WernerNondistill
