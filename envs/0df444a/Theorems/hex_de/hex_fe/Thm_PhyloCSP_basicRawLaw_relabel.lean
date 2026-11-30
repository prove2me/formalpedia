-- Prove2me | Theorems.hex_de.hex_fe.Thm_PhyloCSP_basicRawLaw_relabel
-- name    : PhyloCSP.basicRawLaw_relabel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:21.618244+00:00
-- url     : https://prove2.me/theorems/defe7e25-7461-5e61-a930-833066f6d42e
-- title:
--   Basic transformations respect relabelings
-- statement:
--   Let $B$ be a template, $p$ a law on its locations and $\nu$ a centrally symmetric law on sign vectors $\{\pm1\}^{E(B)}$. Let $S,S'\subset\mathbb N$ be finite and $\sigma:S\to S'$ a bijection. For every input tree $T$ on $S$ and every relation $R$ on $S$,
--   $$
--   \Pr\big(G[\sigma T]=\sigma R\big)=\Pr\big(G[T]=R\big),
--   $$
--   where $G[\cdot]$ is the basic transformation with parameters $(B,p,\nu)$ (`basicRawLaw`).
--
--   The formal construction labels children by the side of the least leaf. A bijection need not preserve the order, so this convention may change at some nodes; central symmetry of $\nu$ compensates, as the paper remarks after Definition 3.3. Together with the tree property of the output, this makes every finite mixture of basic transformations a tree transformation.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Definition 3.3 and the remark after it, p.8 (the law does not depend on the labels of the children because nu is centrally symmetric)

import Mathlib
import Definitions.hex_4b.hex_14.Def_PhyloCSP_basicRawLaw
import Definitions.hex_ec.hex_b1.Def_PhyloCSP_Pattern

set_option autoImplicit false

namespace PhyloCSP

theorem basicRawLaw_relabel (B : Template) (p : PMF B.Loc) (ν : PMF (B.Edge → Bool))
    (hν : IsCentrallySymmetric ν) (S S' : Finset ℕ) (σ : ↥S ≃ ↥S') (T : Pattern ↥S)
    (R : ↥S → ↥S → ↥S → Bool) :
    basicRawLaw B p ν (T.relabel σ).1 (fun a b c => R (σ.symm a) (σ.symm b) (σ.symm c)) =
      basicRawLaw B p ν T.1 R := by sorry

end PhyloCSP
