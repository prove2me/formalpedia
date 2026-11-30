-- Prove2me | Theorems.hex_ea.hex_a4.Thm_ChenCapacityTerminals_Exact_Oracle_exists_integral_lawful_oracle
-- name    : ChenCapacityTerminals.Exact.Oracle.exists_integral_lawful_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:26:36.433907+00:00
-- url     : https://prove2.me/theorems/eaa43675-fbfb-5444-a9c9-197b9a5c9928
-- title:
--   Some lawful exact oracle returns integral flows on integer-capacity queries
-- statement:
--   This records, for the mission's exact oracle interface, that the fixed-pair oracle of the source may be assumed to return integral flows on integral inputs. The source relies on this in Corollary 5.1 ("After clearing the denominator, choose an integral maximum flow in the assignment network. Its assigned shares in scaled units are integers, so the directed network also satisfies the capacity hypothesis") and in Section 4 ("The thresholds $U$ and original capacities are integral").
--
--   There exists a lawful exact oracle $O$ with the following property. On every valid fixed-pair query whose network is loopless and has integer capacities, every flow value returned by $O$ is an integer. Lawful means that on every valid query $O$ returns an arc-indexed flow and a sink side forming a flow-cut answer with the correct length.
--
--   **Formalization Note.** Queries, answers and lawfulness are the mission's `ExactQuery`, `ExactAnswer` and `LawfulExactOracle`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1 ('choose an integral maximum flow in the assignment network') and Section 4 ('The thresholds U and original capacities are integral').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem exists_integral_lawful_oracle :
    -- some lawful exact oracle returns integral flows on every loopless integer-capacity query
    ∃ O : ExactQuery → ExactAnswer, LawfulExactOracle O ∧
      ∀ Q : ExactQuery, Q.Valid → (∀ e ∈ Q.graph.arcs, e.tail ≠ e.head) →
        (∀ e ∈ Q.graph.arcs, ∃ n : ℤ, e.capacity = n) →
        ∀ y ∈ (O Q).flow, ∃ n : ℤ, y = n := by sorry

end ChenCapacityTerminals.Exact.Oracle
