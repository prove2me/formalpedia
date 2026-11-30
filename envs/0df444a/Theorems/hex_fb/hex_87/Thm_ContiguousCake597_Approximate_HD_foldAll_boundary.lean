-- Prove2me | Theorems.hex_fb.hex_87.Thm_ContiguousCake597_Approximate_HD_foldAll_boundary
-- name    : ContiguousCake597.Approximate.HD.foldAll_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:28.747096+00:00
-- url     : https://prove2.me/theorems/fb87afdb-abd1-591b-96b9-653d78cee0ee
-- title:
--   Folding preserves the StrongSperner boundary conditions
-- statement:
--   If a StrongSperner instance $I$ satisfies the boundary conditions, then so does its folded instance $\mathrm{fold}(I)$: on every face $x_i=1$ the label is $+1$ in coordinate $i$, and on every face $x_i=8$ it is $-1$.
-- source:
--   Snake embedding of Deligkas–Fearnley–Hollender–Melissourgos, Constant inapproximability for PPA, arXiv:2201.10011 (STOC 2022), §4 (folding a dimension into a width-8 snake), adapted from Tucker to StrongSperner labelings; used by DFHM arXiv:2209.15149 Remark 3 (StrongSperner hardness for small M)

import Definitions.hex_aa.hex_38.Def_ContiguousCake597_Approximate_HDFold

namespace ContiguousCake597.Approximate.HD

theorem foldAll_boundary (I : SSInst) (h : I.Boundary) : (foldAll I).Boundary := by sorry

end ContiguousCake597.Approximate.HD
