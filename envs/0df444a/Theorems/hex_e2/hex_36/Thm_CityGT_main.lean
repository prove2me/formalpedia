-- Prove2me | Theorems.hex_e2.hex_36.Thm_CityGT_main
-- name    : CityGT.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:57.030829+00:00
-- url     : https://prove2.me/theorems/e2365930-f89f-5b08-bcb4-2c0c96f21a8e
-- title:
--   Random permutations of $\{0,1\}^n$ resist $2^{n/5}$ advice and queries
-- statement:
--   Let $n=5t$ with $t\ge6$, and let $X=\{0,1\}^n$. Let $A$ be an inverter with $a\le2^t$ bits of advice in which every $A(s,y)$ makes at most $q\le2^t$ queries, and let $\mathrm{adv}$ be any function from permutations of $X$ to $[2^a]$. Then
--   $$\Pr_\pi\big[\,2^{4t}\le|\mathrm{Inv}_A(\mathrm{adv}(\pi),\pi)|\,\big]\le\frac{1}{2^{2^t}}.$$
--   That is, with advice and queries bounded by $2^{n/5}$, inverting a $2^{-n/5}$ fraction of all points happens for at most a $2^{-2^{n/5}}$ fraction of permutations.
-- source:
--   R. Gennaro, L. Trevisan, Lower Bounds on the Efficiency of Generic Cryptographic Constructions, FOCS 2000, https://eprint.iacr.org/2000/017 (random permutations are one-way against non-uniform oracle circuits of size 2^{n/5}, by compression); journal version with Y. Gertner, J. Katz, SIAM J. Comput. 35(1), 2005, https://doi.org/10.1137/S0097539704443276.

import Definitions.hex_87.hex_17.Def_CityGT

namespace CityGT

/-- **Gennaro–Trevisan.** Let `n = 5t` with `t ≥ 6`. For every inverter of a permutation of
`{0,1}^n` with at most `2^{n/5}` bits of advice (an arbitrary function of the permutation)
and at most `2^{n/5}` queries, the probability over a uniform permutation that it inverts at
least a `2^{-n/5}` fraction of all points (that is, `2^{4n/5}` points) is at most
`2^{-2^{n/5}}`. -/
theorem main (t : ℕ) (ht : 6 ≤ t) {a q : ℕ} (ha : a ≤ 2 ^ t) (hq : q ≤ 2 ^ t)
    (A : Inverter (Fin (5 * t) → Bool) a) (hA : ∀ s y, (A s y).QueryBounded q)
    (adv : Equiv.Perm (Fin (5 * t) → Bool) → Fin (2 ^ a)) :
    probPerm (fun π => 2 ^ (4 * t) ≤ (inverted A (adv π) π).card) ≤ 1 / 2 ^ (2 ^ t) := by sorry

end CityGT
