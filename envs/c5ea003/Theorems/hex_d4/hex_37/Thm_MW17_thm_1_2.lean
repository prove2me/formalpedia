-- Prove2me | Theorems.hex_d4.hex_37.Thm_MW17_thm_1_2
-- name    : MW17.thm_1_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T18:54:28.034683+00:00
-- url     : https://prove2.me/theorems/d43750f7-b806-440b-a919-84dbea209fb8
-- title:
--   Theorem 1.2 (repaired): a Turing machine with unbounded accepted prescribed time has no bounded simulation
-- statement:
--   Let $M$ be a Turing machine that halts on every input within time $t(n)$ and space $s(n)$ (`HaltsWithinTimeSpace`), and such that accepted inputs occur at arbitrarily large values of $t(|x|)$ (`AcceptingTimeUnbounded`). Then for no simulator family $F$ over any glue label type, no distinguished tile $H$ and no function $B$ is $(F,H)$ a bounded simulation of $M$ with time $t$, space $s$ and box size $B$ (the conditions 1-2 of Theorem 1.2). Proof idea (Section 7): choose an accepted input whose prescribed time is at least $40(|V|+3)+2$; the augmented family has the exact shape of $\mathcal T_N$ with $N\ge 20(|S'|+1)$ at scale $2B$, contradicting the shape form of Theorem 6.1. Machine model: a deterministic one-tape TM0 machine over the tape alphabet $\{\text{blank},0,1\}$, accepting by halting in an accepting state, with space counting the input cells; condition 2 is required of every producible terminal assembly; the "if and only if $M$ accepts $x$" applies to the clause on $H$ only, so on rejection the condition is its literal negation (no $H$, or some $H$ off the rightmost column), which asks less of a simulator than "no tile" and makes the impossibility stronger. This replaces the printed step "large input implies large time" by accepted-time unboundedness; the printed statement for an arbitrary machine is false (a machine accepting everything in time one has a bounded simulation).
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 1.2 and its proof in Section 7; tile 142ce52f3, Tile/MW17/Thm_MW17_thm12.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

/-- **Theorem 1.2**, general repaired scope.

Source: the actual Section 7 contradiction after replacing the invalid
“large input implies large time” step by accepted-time unboundedness.
Reading followed: the common general form, using the merged reduction above.

The halting/time/space premise records the intended machine-bound semantics;
the contradiction itself selects only an accepted input with a sufficiently
large prescribed time parameter. -/
theorem thm_1_2
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    (hhalts : M.HaltsWithinTimeSpace t s)
    (hlarge : M.AcceptingTimeUnbounded t)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label) :
    ¬ BoundedSimulation M t s B F H := by sorry

end MW17
