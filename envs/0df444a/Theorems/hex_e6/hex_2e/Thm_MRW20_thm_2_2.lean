-- Prove2me | Theorems.hex_e6.hex_2e.Thm_MRW20_thm_2_2
-- name    : MRW20.thm_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-28T14:49:19.637091+00:00
-- url     : https://prove2.me/theorems/e62e7d98-b490-532f-ad96-ee871afc3a90
-- title:
--   Theorem 2.2 (Jordan Curve Theorem): the complement of a simple closed curve has two regions, each with the curve as its frontier
-- statement:
--   Let $c:[0,1]\to\mathbb R^2$ be continuous with $c(0)=c(1)$ and injective on $[0,1)$, and let $C=c([0,1])$. Then $\mathbb R^2\setminus C$ is the disjoint union of a bounded connected open region $U$ (the points off $C$ whose component of $\mathbb R^2\setminus C$ is bounded) and an unbounded connected open region $V$ (the points off $C$ whose component is unbounded), and the curve is the frontier of each: $$\partial U=\partial V=C.$$
--
--   In the formal statement a curve is a set $C$ that is the image of such a loop (`IsJordanCurve`), and `IsSeparating C` says that $C$ is a curve, that the sets `inside C` and `outside C` (defined through components of the complement) are connected, and that each has frontier $C$.
--
--   *Formalization Note.* The printed sentence "a simple closed curve $c$ cuts $\mathbb R^2$ into two connected components" is read as a statement about the complement of the image of $c$. "Simple closed" is read as a loop on $[0,1]$ with $c(0)=c(1)$ that is injective on $[0,1)$; a map injective on all of $[0,1]$ cannot be closed.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012 (v1), p. 12, Theorem 2.2 (Jordan Curve Theorem), with two repairs (closed loop on [0,1] injective on [0,1); regions as complement components). Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.RealPlane.theorem_2_2 (Tile/MRW20/RealPlane/Jordan.lean). Definitions of the Schoenflies development of A. Begue, github.com/alonamaloh/schoenflies-lean.

import Definitions.hex_0e.hex_19.Def_SchoenfliesCurveCore
import Definitions.hex_a8.hex_bd.Def_Schoenflies_CrosscutCells
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem thm_2_2 {C : Set Schoenflies.Plane} (hC : Schoenflies.IsJordanCurve C) :
    Schoenflies.IsSeparating C := by sorry
end MRW20
