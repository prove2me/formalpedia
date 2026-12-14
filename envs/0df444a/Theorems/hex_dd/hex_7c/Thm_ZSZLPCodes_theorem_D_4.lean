-- Prove2me | Theorems.hex_dd.hex_7c.Thm_ZSZLPCodes_theorem_D_4
-- name    : ZSZLPCodes.theorem_D_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:18.663626+00:00
-- url     : https://prove2.me/theorems/dd7c96c7-e6fe-5f0c-b6c5-1a2a2897e8ba
-- title:
--   Theorem D.4 — Tanner girth of the five-block lifted-product code is at most $8$
-- statement:
--   Let $G$ be a finite group and $a,b,c,d\in\mathbb F_2[G]$ trinomials with distinct monomial terms, and let $H_X,H_Z$ be defined by (1) with $A=L[a]$, $B=L[b]$, $C=R[c]$, $D=R[d]$. Then the Tanner graphs of $H_X$ and $H_Z$ satisfy
--   $$\mathrm{girth}(H_X)\le8,\qquad\mathrm{girth}(H_Z)\le8.$$
--
--   Differences from the source:
--   - encoding: girth (Definition C.4); trinomial with distinct monomial terms → egirth of the Tanner graph (⊤ if acyclic, so the bound asserts a cycle); wt = 3; reason: Lean convention; same instances
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Theorem D.4, pp. 61–63

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode
import Definitions.hex_a3.hex_ec.Def_ZSZLPCodes_TannerGraph

namespace ZSZLPCodes

/-- Theorem D.4 (arXiv:2607.27644v1, p. 61): for a finite group `G` and trinomials
`a, b, c, d ∈ F₂[G]` with distinct monomial terms, the code (1) with
`A = L[a], B = L[b], C = R[c], D = R[d]` has `girth(H_X) ≤ 8` and `girth(H_Z) ≤ 8`. -/
theorem theorem_D_4 {G : Type*} [Group G] [Fintype G] (a b c d : GA G)
    (ha : IsTrinomial a) (hb : IsTrinomial b) (hc : IsTrinomial c) (hd : IsTrinomial d) :
    girth (lpHX a b c d) ≤ 8 ∧ girth (lpHZ a b c d) ≤ 8 := by sorry

end ZSZLPCodes
