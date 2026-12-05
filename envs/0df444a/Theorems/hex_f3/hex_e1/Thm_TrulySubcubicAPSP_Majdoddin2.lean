-- Prove2me | Theorems.hex_f3.hex_e1.Thm_TrulySubcubicAPSP_Majdoddin2
-- name    : TrulySubcubicAPSP.Majdoddin2
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T07:30:05.355004+00:00
-- url     : https://prove2.me/theorems/f3e1311d-3e85-5a96-ae21-d05e51a17a78
-- title:
--   APSP in $O(n^{2.99389})$ word-RAM steps
-- statement:
--   For every fixed $\kappa\in\mathbb N$, there exist one finite deterministic word-RAM program $P$, one natural constant $b$, and one step-bound function $T$ that work for every input size $n$, including $n=0,1$, and for every word width $W\ge b(\operatorname{Nat.log2}(n)+1)$, on inputs whose encoded integers have absolute value at most $n^\kappa$. For a directed $n$-vertex graph with integer weights and no negative-weight closed walk, the run halts with the specified verdict and computes all exact shortest-path distances within $T(n)$ word-RAM steps, where $T(n)=O(n^{2.99389})$. Each ordered pair receives a flag and a distance: flag one requires an attained minimum path weight, flag zero requires no path, with the distance cell unconstrained. Negative edge weights and missing edges are permitted, empty paths give diagonal distance zero, and no assumptions about other algorithms appear in the theorem. This is the weak fixed-exponent corollary of Corollary D of the cited v2 paper, which proves APSP in $n^{2.99388+o(1)}$ time using the certified matrix interface $\mathsf H(2/25,0.0765)$.
-- source:
--   https://github.com/Majdoddin/formal-math/blob/56c598548d70c7eed7d0e9082d148114cab50966/papers/thin-matrix-products-v2/main.tex, Corollary D (Corollary x:cor:fg(e)) and Theorem C; fixed-exponent rounding of n^{2.99388+o(1)} at delta = 0.00001

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Majdoddin2 :
    TrulySubcubicAPSP.APSP.SolvedInTime 2.99389 := by sorry
