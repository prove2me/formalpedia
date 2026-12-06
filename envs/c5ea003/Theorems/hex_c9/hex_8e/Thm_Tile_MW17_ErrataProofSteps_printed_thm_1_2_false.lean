-- Prove2me | Theorems.hex_c9.hex_8e.Thm_Tile_MW17_ErrataProofSteps_printed_thm_1_2_false
-- name    : Tile.MW17.ErrataProofSteps.printed_thm_1_2_false
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:27:34.990664+00:00
-- url     : https://prove2.me/theorems/c98e72a0-658a-4aec-9149-c307d9a06e86
-- title:
--   Theorem 1.2 as printed is false: a one-step accept-all machine has a bounded simulation
-- statement:
--   Theorem 1.2 of the paper states, for every Turing machine $M$ that halts on all inputs within time $t(n)$ and space $s(n)$, that there is no pair $(V,B_M)$ of a temperature-1 tile set and a box size such that the systems $(V,\sigma_x,1)$ satisfy conditions 1 and 2 (every producible terminal assembly lies in the box-row of $t(n)$ boxes of size $B_M(n)$, reaches the last box, and contains the distinguished tile $H$ on the rightmost column if and only if $M$ accepts $x$). This node refutes that literal statement over the same definitions used for the repaired theorem `MW17.thm_1_2`:
--
--   $$\exists\,M,\ t,\ s,\ B,\ F,\ H:\quad M\text{ halts within }(t,s)\ \wedge\ \forall n,\ t(n)=1\ \wedge\ \forall x,\ M\text{ accepts }x\ \wedge\ \mathrm{BoundedSimulation}(M,t,s,B,F,H).$$
--
--   The witness:
--
--   1. $M$ is the machine with control states `start` and `accept` (the definition bundle `MW17_errata_thm12`) that on every scanned symbol writes a blank, enters `accept` and halts; it accepts every input after one transition;
--   2. $t(n)=1$, $s(n)=n+1$ (the space measure counts the input cells) and $B(n)=\max(2,n+1)$;
--   3. $F$ is a fixed temperature-1 family with two tile types over the label type `Unit`: a seed tile $A$ at $(0,0)$ exposing one east glue, and $H$ exposing the matching west glue, which can only attach at $(1,0)$.
--
--   Every producible terminal assembly is $\{A@(0,0),H@(1,0)\}$, which lies in the $B(n)\times B(n)$ box, meets the last box and carries $H$ on its rightmost column, matching acceptance of every input.
--
--   The repaired Theorem 1.2 (`MW17.thm_1_2`) adds the hypothesis that accepted inputs have unbounded prescribed time, which this machine violates since $t\equiv1$.
-- source:
--   P.-É. Meunier, D. Woods, The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation, STOC 2017, https://arxiv.org/abs/1702.00353v2, Theorem 1.2 (p. 6, repeated p. 42), refuted as printed; tile 142ce52f3, Tile/MW17/Errata/Thm12Printed.lean.

import Definitions.hex_6a.hex_1e.Def_MW17_shape
import Definitions.hex_cc.hex_b6.Def_MW17_errata_thm12

namespace Tile.MW17.ErrataProofSteps

open Geometry ATAM

/-- **Literal printed Theorem 1.2 is false.**  There is a total machine with
constant prescribed time one, a valid space bound, and a fixed two-tile
temperature-one family satisfying every field of `BoundedSimulation`. -/
theorem printed_thm_1_2_false :
    ∃ (M : _root_.MW17.BoundedTM.Machine FastAccept.State)
      (t s B : ℕ → ℕ)
      (F : _root_.MW17.SimulatorFamily Unit)
      (H : _root_.MW17.TTy Unit),
      M.HaltsWithinTimeSpace t s ∧
      (∀ n, t n = 1) ∧
      (∀ x : _root_.MW17.BoundedTM.Input, M.Accepts x) ∧
      _root_.MW17.BoundedSimulation M t s B F H := by sorry

end Tile.MW17.ErrataProofSteps
