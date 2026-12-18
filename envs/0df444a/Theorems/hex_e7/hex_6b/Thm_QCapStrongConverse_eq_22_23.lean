-- Prove2me | Theorems.hex_e7.hex_6b.Thm_QCapStrongConverse_eq_22_23
-- name    : QCapStrongConverse.eq_22_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:11:46.181375+00:00
-- url     : https://prove2.me/theorems/e76b2903-e211-5432-99b6-ac2fd42d5f32
-- title:
--   Eqs. (22)-(23) — the strong-converse exponents $E_{sc,eg}(r,\mathcal N)$ and $E_{sc,c}(r,\mathcal N)$ exist and lie in $[0,r]$
-- statement:
--   For codes with $M\ge2^{nr}$ let $F^\star_{eg}(n,r)$ and $P^\star_s(n,r)$ be the supremal entanglement-generation fidelity and classical success probability. For every $r\ge0$ the limits
--   $$E_{sc,eg}(r,\mathcal N)=\lim_{n\to\infty}-\frac1n\log F^\star_{eg}(n,r),\qquad(22)\qquad E_{sc,c}(r,\mathcal N)=\lim_{n\to\infty}-\frac1n\log P^\star_s(n,r)\qquad(23)$$
--   exist and lie in $[0,r]$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional quantum channel $\mathcal N:A\to B$ → a Stinespring isometry `U : Matrix (B × E) A ℂ` with `Uᴴ * U = 1`, $\mathcal N=\mathrm{Tr}_E(U\cdot U^\dagger)$, $\mathcal N^{\otimes n}$ given by the product isometry `tensorPow U n`; reason: every finite-dimensional channel has a Stinespring dilation, so quantifying over finite E and isometries U is quantifying over every channel; the paper fixes such a dilation (pp. 5-6)
--   - encoding: $E_{sc,eg}(r,\mathcal N)=\lim_n-\frac1n\log F^\star_{eg}(n,r)$ and $E_{sc,c}(r,\mathcal N)=\lim_n-\frac1n\log P^\star_s(n,r)$ → `Tendsto (egExpSeq U r) atTop (𝓝 ·)` and `Tendsto (cExpSeq U r) atTop (𝓝 ·)`, the sequences indexed from $n=1$; reason: Tendsto states existence and value of the limit together, as the paper's lim does
--   - encoding: a decoder / local channel (CPTP map) → `KrausChannel X Y`: finitely many Kraus operators with $\sum_j K_j^\dagger K_j=1$, acting as $\sum_j (1_R\otimes K_j)\rho(1_R\otimes K_j)^\dagger$ on a reference; reason: every finite-dimensional CPTP map has such a Kraus form
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Eqs., p. 7, Eqs. (22)-(23)

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse

/-- **Eqs. (22)–(23) (existence of the strong-converse exponents).** arXiv:2609.08998v1,
Eqs. (22)–(23), p. 7. For every `r ≥ 0` the limits
`E_sc,eg(r, 𝒩) = lim_n −(1/n) log F⋆_eg(n, r)` and `E_sc,c(r, 𝒩) = lim_n −(1/n) log P⋆_s(n, r)`
exist and lie in `[0, r]`. -/
theorem eq_22_23 {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    (∃ L ∈ Set.Icc 0 r, Tendsto (egExpSeq U r) atTop (𝓝 L)) ∧
    (∃ L ∈ Set.Icc 0 r, Tendsto (cExpSeq U r) atTop (𝓝 L)) := by sorry

end QCapStrongConverse
