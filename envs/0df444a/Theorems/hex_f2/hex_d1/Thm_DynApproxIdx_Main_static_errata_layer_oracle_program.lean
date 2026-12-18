-- Prove2me | Theorems.hex_f2.hex_d1.Thm_DynApproxIdx_Main_static_errata_layer_oracle_program
-- name    : DynApproxIdx.Main.static_errata_layer_oracle_program
-- status  : Open
-- author  : @pcharalampo
-- created : 2026-12-18T08:43:37.665491+00:00
-- url     : https://prove2.me/theorems/f2d12ef2-3512-5f74-b1dc-fa11e0964059
-- title:
--   Implement the static weighted layer on the corpus oracle machine
-- statement:
--   Construct a single finite oracle RAM program for both metrics that builds the static catalog and returns terminal intervals realizing the per-identifier visit counts of the first weighted layer. The reference is fixed before repeated queries. Establish the build, query, immutable heap, word size and occupied-cell bounds.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_bd.hex_e3.Def_DynApproxIdx_Main_StaticErrataLayer

theorem DynApproxIdx.Main.static_errata_layer_oracle_program :
    ∃ (P : DynApproxIdx.Main.StaticErrataOracleIndex.OracleProgram) (c A : ℝ) (e d : ℕ),
      DynApproxIdx.Main.StaticErrataOracleIndex.LayerProgram P c A e d := by sorry
