-- Prove2me | Theorems.hex_e6.hex_04.Thm_PhyloCSP_rawOut_isTreeRel
-- name    : PhyloCSP.rawOut_isTreeRel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:49.220416+00:00
-- url     : https://prove2.me/theorems/e6047437-ed50-56cd-b191-af9b0ca8dd96
-- title:
--   The output of a basic transformation is a binary tree
-- statement:
--   Let $B$ be a template, $T$ a rooted binary tree on a finite linearly ordered leaf set $X$, $\xi:X\to L(B)\sqcup E(B)$ a location assignment and $r$ an assignment of sign vectors $r(v)\in\{\pm1\}^{E(B)}$ to the internal nodes of $T$. Then the deterministic output relation $\mathrm{Out}_B(T;\xi,r)$ of Definition 3.3 (`rawOut`) is a binary tree structure:
--   $$
--   \mathrm{IsTreeRel}\big(\mathrm{Out}_B(T;\xi,r)\big).
--   $$
--   In Definition 3.3 the output is described as the tree built in steps 2–4, while `rawOut` gives it by its rooted triplets. This result confirms that these triplets always form a tree, so the output law of a basic transformation is a probability law on trees.
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Definition 3.3, p.8 (steps 1-4 return a rooted binary tree on the input leaves)

import Mathlib
import Definitions.hex_aa.hex_50.Def_PhyloCSP_rawOut
import Definitions.hex_80.hex_ec.Def_PhyloCSP_IsTreeRel

set_option autoImplicit false

namespace PhyloCSP

theorem rawOut_isTreeRel {X : Type} [Fintype X] [LinearOrder X] (B : Template)
    (C : X → X → X → Bool) (hC : IsTreeRel C) (ξ : X → B.Loc) (r : IntNode C → B.Edge → Bool) :
    IsTreeRel (fun a b c => decide (rawOut B C ξ r a b c)) := by sorry

end PhyloCSP
