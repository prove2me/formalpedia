-- Prove2me | Theorems.hex_db.hex_e3.Thm_CyclicBinaryMarginals_closed_marginals_iff_two_layer_flows
-- name    : CyclicBinaryMarginals.closed_marginals_iff_two_layer_flows
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:32:25.99347+00:00
-- url     : https://prove2.me/theorems/dbe37060-49fc-56af-be06-73655c30cf25
-- title:
--   Binary cyclic edge marginals are realizable exactly by two start-tagged layered flows
-- statement:
--   Given a cyclic sequence of binary endpoint edge marginals, a global probability distribution on closed binary paths realizing them exists if and only if two nonnegative families of layer flows, one for each initial bit, realize the same edge tables by addition. Each flow begins and ends at its initial bit. With n edges this uses two 2-by-2 tables per edge, not one variable per global word.
-- source:
--   Formalized research result, inventory entry P07-03.

import Definitions.hex_10.hex_04.Def_B66P0703
open CyclicBinaryMarginals

theorem CyclicBinaryMarginals.closed_marginals_iff_two_layer_flows (n : Nat) (T : List CyclicBinaryMarginals.Table) : CyclicBinaryMarginals.closedWitness n T ↔ CyclicBinaryMarginals.closedFlows n T := by sorry
