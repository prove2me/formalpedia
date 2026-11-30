-- Prove2me | Theorems.hex_7d.hex_33.Thm_HypersmoothCounterexamples_Comparisons_periodRankReduction
-- name    : HypersmoothCounterexamples.Comparisons.periodRankReduction
-- status  : Open
-- author  : @username
-- created : 2026-11-27T15:04:21.784261+00:00
-- url     : https://prove2.me/theorems/7d33b67a-f19f-4c5f-9958-618a949e7a79
-- title:
--   Lemma 7.1 — Reducibility on an eventual-period stratum
-- statement:
--   For an array $x$, the group $P_x$ consists of differences between crop vectors whose forward translates of $x$ are equal. The relation $C_r$ is the full Cantor-alphabet shift.
--
--   Fix a standard Borel alphabet $A$ and a subgroup $P\leq\mathbb Z^D$. Put
--   $r=\operatorname{rank}(\mathbb Z^D/P)$. On $\{x:P_x=P\}$ the relation
--   $E_D^A$ is smooth if $r=0$. If $r>0$ it reduces to the free part of
--   $C_r$.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript, Lemma 7.1 (lem:period-rank), TeX line 884

import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

theorem HypersmoothCounterexamples.Comparisons.periodRankReduction
    (D : ℕ) (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (P : AddSubgroup (Fin D → ℤ)) :
    let r := periodQuotientRank D P
    (r = 0 → Smooth (PeriodStratumRel D A P)) ∧
      (0 < r → BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor)) := by sorry
