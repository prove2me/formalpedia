-- Prove2me | Theorems.hex_df.hex_71.Thm_ChenCapacityTerminals_Exact_AppA_construction_sizes
-- name    : ChenCapacityTerminals.Exact.AppA.construction_sizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:55:54.984413+00:00
-- url     : https://prove2.me/theorems/df71c0c2-e51e-4056-a138-091700583a54
-- title:
--   Proposition A.1: $|S|=(n-\sqrt n)/4$, $F\ge 2n/3$, cluster mass $<67d$, threshold $>85d$
-- statement:
--   These are the size counts in the construction of Proposition A.1 (the initial probe schedule can miss a large optimum).
--
--   Let $d\ge512$ be divisible by $64$ (the proposition takes a power of two), and set $n=d^2$. There are $k=d/4$ target clusters of $b=d-1$ vertices each and $c=64$ anchors. The filler count is
--   $$F=n-(kb+1+c+18d),$$
--   and $m\ge128F$ (the filler circulant alone has $128F$ arcs). Then:
--
--   1. $4kb=n-d$, so the optimum $S$, the union of the clusters, has $|S|=(n-\sqrt n)/4$;
--   2. $3F\ge 2n$, i.e. $F\ge 2n/3$;
--   3. the $d/64$ private pairs, with $16d$ private supporters each, use exactly $n/4$ fillers, and $n/4\le F$;
--   4. hitting the sixteen disjoint full groups of each private pair needs $16\cdot(d/64)=d/4$ probes;
--   5. the indegree-plus-one mass of a cluster satisfies $(c+2)b+c<67d$;
--   6. the weighted separator threshold satisfies
--   $$\Bigl\lceil\frac{(m+n)\,d}{n}\Bigr\rceil>85d .$$
--
--   In the paper: "use all remaining $F=n-(kb+1+c+18d)\ge 2n/3$ vertices as fillers", "this uses $n/4\le F$ fillers", "hitting those groups requires at least $16(d/64)=d/4$ probes", "Its indegree-plus-one mass is $(c+2)b+c<67d$", and "The weighted threshold $\lceil(m+n)d/n\rceil$ exceeds $85d$ because $m\ge128F$".
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, Proposition A.1 (|S| = (n − √n)/4) and its proof: filler count F ≥ 2n/3, private supporters n/4 ≤ F, 16(d/64) = d/4 probes, cluster mass (c + 2)b + c < 67d, threshold ⌈(m+n)d/n⌉ > 85d since m ≥ 128F.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppA

theorem construction_sizes (d n k b c F m : ℕ) (hd : 512 ≤ d) (h64 : 64 ∣ d) (hn : n = d ^ 2)
    (hk : k = d / 4) (hb : b = d - 1) (hc : c = 64) (hF : F = n - (k * b + 1 + c + 18 * d))
    (hm : 128 * F ≤ m) :
    -- |S| = k b = (n - √n)/4
    4 * (k * b) = n - d ∧
    -- the fillers are at least 2n/3 of the vertices, and the private supporters fit
    2 * n ≤ 3 * F ∧ (d / 64) * (16 * d) = n / 4 ∧ n / 4 ≤ F ∧
    -- d/64 private pairs with sixteen disjoint groups each force d/4 probes
    16 * (d / 64) = d / 4 ∧
    -- indegree-plus-one mass of a cluster
    (c + 2) * b + c < 67 * d ∧
    -- the weighted separator threshold exceeds 85 d
    85 * d < ⌈((m + n : ℕ) : ℝ) * d / n⌉₊ := by sorry

end ChenCapacityTerminals.Exact.AppA
