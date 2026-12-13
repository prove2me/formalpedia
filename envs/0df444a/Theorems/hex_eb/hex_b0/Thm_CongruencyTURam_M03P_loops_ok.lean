-- Prove2me | Theorems.hex_eb.hex_b0.Thm_CongruencyTURam_M03P_loops_ok
-- name    : CongruencyTURam.M03P.loops_ok
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-13T17:19:12.614925+00:00
-- url     : https://prove2.me/theorems/ebb08cfd-dc85-56ce-b31c-2fb4e847a215
-- title:
--   Correctness of the three input copy loops for Lemma 25
-- statement:
--   From a bounded state with the correct header constants and relocated input, the three loops copy the matrix and right-hand side into both LP memories and place the negated cut row and objective vector in the second. They preserve the unused tails and satisfy the stated instruction and register bounds.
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

theorem CongruencyTURam.M03P.loops_ok {E : Env} {Y : Lay} {I : List ℤ} {r : ℕ → ℤ} (hI : InL Y I)
    (hB : Big E Y I) (h : Ready E Y I r) :
    Runs (Fits E.Bb) loops r (Packed E Y I r) (loopCost Y) := by sorry
