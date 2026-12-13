-- Prove2me | Theorems.hex_e1.hex_a9.Thm_CongruencyTURam_Call_sim_detRun
-- name    : CongruencyTURam.Call.sim_detRun
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T17:19:07.800121+00:00
-- url     : https://prove2.me/theorems/e1a999ee-33a9-52e8-a85f-14a40f875a1b
-- title:
--   Simulation of a deterministic integer RAM program in interleaved memory
-- statement:
--   Suppose a program satisfies DetRunOK on J and the host contains its initial registers at base + 2j with a disjoint scratch area. Under the stated magnitude bound, the simulator reproduces its time-bounded final registers, preserves locations outside the guest region and scratch registers, and uses at most (p(|J|)+1)(3|P|+18)+4 instructions.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable
import Definitions.hex_e7.hex_5d.Def_CongruencyTU_Pattern
import Definitions.hex_9f.hex_46.Def_CongruencyTU_RamToolkit
import Definitions.hex_58.hex_82.Def_CongruencyTU_M03Data
import Definitions.hex_a9.hex_64.Def_CongruencyTU_M03Machine

open Matrix CongruencyTU CongruencyTU.M03 CongruencyTURam CongruencyTURam.M03P CongruencyTURam.Call

theorem CongruencyTURam.Call.sim_detRun {B : ℤ} {P : Program} {J : List ℤ} {p q : Polynomial ℕ} (hP : DetRunOK P J p q)
    {w base : ℕ} {r : ℕ → ℤ} (hr : Bounded B r) (hb : r w = base) (hwb : w + 7 ≤ base)
    (hin : Match base r (initState J).reg)
    (hB : (base : ℤ) + 2 * (2 ^ q.eval (bitSize J) + mag P) ≤ B) :
    Runs (Bounded B) (sim w P) r
      (fun r' => Bounded B r' ∧ Match base r' (run P noOracle noCoins J (p.eval J.length)).reg ∧
        Keep w base r r') ((p.eval J.length + 1) * (3 * P.length + 18) + 4) := by sorry
