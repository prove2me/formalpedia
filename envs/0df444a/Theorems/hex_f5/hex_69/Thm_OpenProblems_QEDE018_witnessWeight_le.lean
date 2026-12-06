-- Prove2me | Theorems.hex_f5.hex_69.Thm_OpenProblems_QEDE018_witnessWeight_le
-- name    : OpenProblems.QEDE018.witnessWeight_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:07:45.031048+00:00
-- url     : https://prove2.me/theorems/f5699748-cfba-5e23-ab2a-fa031f32e33b
-- title:
--   Counting transitive commuting permutation pairs
-- statement:
--   For $a\ge1$ let $w(a)$ be the number of ordered pairs $(r,u)$ of commuting permutations of $[a]=\{0,\dots,a-1\}$ that generate a transitive action (for all $s,t$ there are integers $x,y$ with $r^x u^y(s)=t$), and $\kappa(a)=w(a)/a!$ (`witnessWeight a`). Then
--   $$\kappa(a)\le a.$$
--
--   This crude bound makes the series $\sum_a\kappa(a)\lambda^a$ converge for $0<\lambda<1$; in fact $w(a)=(a-1)!\,\sigma(a)$, the number of index-$a$ subgroups of $\mathbb Z^2$ times $(a-1)!$.
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness

namespace OpenProblems.QEDE018
theorem witnessWeight_le (a : ℕ) (ha : 1 ≤ a) : witnessWeight a ≤ a := by sorry
end OpenProblems.QEDE018
