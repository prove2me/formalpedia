-- Prove2me | Theorems.hex_dc.hex_e7.Thm_ChenCapacityTerminals_Exact_reverse_cut_complement
-- name    : ChenCapacityTerminals.Exact.reverse_cut_complement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:49:50.040435+00:00
-- url     : https://prove2.me/theorems/dce770a6-2662-467b-ab62-e44557fcef1f
-- title:
--   Entering cut in $G^{\mathrm{rev}}$ equals the entering cut of the complement in $G$
-- statement:
--   Let $G=(V,E,c)$ be a capacitated directed multigraph whose arcs have both endpoints in $V$, and let $G^{\mathrm{rev}}$ be obtained by reversing every arc while keeping its capacity. Write $d^-_H(X)$ for the total capacity of arcs of $H$ entering $X$, that is, with tail in $V\setminus X$ and head in $X$. Then for every set $Y$ of labels,
--
--   $$d^-_{G^{\mathrm{rev}}}(Y)=d^-_G(V\setminus Y).$$
--
--   This identity converts an optimal rooted shore of $G^{\mathrm{rev}}$ (a set avoiding the root) into the complementary shore of $G$ (a set containing the root), which is how the global minimum entering shore is obtained from two rooted runs.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 submission 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 1 (global minimum entering shore from rooted runs on G and on the reversed graph G^rev).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem ChenCapacityTerminals.Exact.reverse_cut_complement (G : Network) (hG : G.Valid) (Y : Finset ℕ) :
    cut (reverseNetwork G) Y = cut G (G.vertices \ Y) := by sorry
