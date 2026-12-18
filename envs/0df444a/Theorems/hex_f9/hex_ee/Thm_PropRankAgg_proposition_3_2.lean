-- Prove2me | Theorems.hex_f9.hex_ee.Thm_PropRankAgg_proposition_3_2
-- name    : PropRankAgg.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:54.815487+00:00
-- url     : https://prove2.me/theorems/f9eee910-3a4a-51c9-9a74-5faff62477fd
-- title:
--   Proposition 3.2 — the Chamberlin–Courant SWF satisfies uJR
-- statement:
--   For every profile $R$ on any number $m$ of candidates, every ranking $\rhd$ maximizing $\sum_{\succ} R(\succ) s(u(\succ, \rhd))$ satisfies uJR for $R$.
--
--   Differences from the source:
--   - encoding: candidates C = {x1, …, xm}; rankings are strict linear orders, ℛ the set of all m! of them → candidates Fin m; a ranking is the published ManipPotential.Ranking m = Equiv.Perm (Fin m), read as a position map (r x = 0-based position of x); reason: each strict linear order on m candidates is exactly one such permutation; same instances
--   - generalization: the Chamberlin–Courant SWF(R) is one ranking chosen with a fixed tie-breaking order → every ranking the Chamberlin–Courant SWF can output on R under some tie-breaking (every maximizer) (a relation); reason: the paper states that all results also hold for the set-valued view (§2, p. 4); the output for any fixed tie-breaking order is one of these, so the Lean statement specializes to the source claim
--   - encoding: uJR threshold R(≻) ≥ 1/C(m,2) → R(≻) · C(m,2) ≥ 1; reason: identical for m ≥ 2; for m ≤ 1 the printed 1/C(m,2) = 1/0 is undefined and the multiplied condition imposes nothing
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Proposition 3.2, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_59.hex_6f.Def_PropRankAgg_UJR
import Definitions.hex_55.hex_a4.Def_PropRankAgg_ChamberlinCourant

open ManipPotential

namespace PropRankAgg

/-- **Proposition 3.2** (arXiv:2508.16177v2, p. 7, PDF 8). The Chamberlin–Courant SWF satisfies
uJR: for every profile `R` on any number `m` of candidates, every ranking `▷` maximizing
`∑_{≻} R(≻) s(u(≻, ▷))` (any tie-breaking) satisfies uJR for `R`. -/
theorem proposition_3_2 {m : ℕ} (R : Ranking m → ℝ) (hR : IsProfile R) (o : Ranking m)
    (ho : IsCCOutput R o) : UJR R o := by sorry

end PropRankAgg
