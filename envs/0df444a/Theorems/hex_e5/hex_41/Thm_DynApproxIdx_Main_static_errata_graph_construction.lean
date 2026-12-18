-- Prove2me | Theorems.hex_e5.hex_41.Thm_DynApproxIdx_Main_static_errata_graph_construction
-- name    : DynApproxIdx.Main.static_errata_graph_construction
-- status  : Open
-- author  : @pcharalampo
-- created : 2026-12-18T11:54:47.079209+00:00
-- url     : https://prove2.me/theorems/e54147a6-b74d-5941-80a6-a889ae74533b
-- title:
--   Build the immutable static errata graph from staged dictionary records
-- statement:
--   Construct a fixed oracle-machine program fragment for both distance measures and every admissible error budget. Starting with the staged dictionary at instruction 40, write the recursive index in high memory, with a root pointer, terminal row references, and the first free address. The static records must include the sorted leaves, reference descriptors, rank trees and child links needed by the traversal. The code must work inside any containing program with that fragment in place. It must finish at the first instruction past the fragment within a fixed polynomial in the binary depth per unit of the explicit storage quota. The quota counts the input, terminal labels and recursive catalogue. Initialization, scratch allocation, label publication and repeated queries are handled by the parent reduction.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_36.hex_69.Def_DynApproxIdx_Main_StaticBuildGraph

theorem DynApproxIdx.Main.static_errata_graph_construction :
    ∃ (core : DynApproxIdx.Main.StaticErrataOracleIndex.OracleProgram) (d b f : ℕ),
      20 ≤ d ∧ DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.BuildGraph core d b f := by sorry
