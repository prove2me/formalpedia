-- Prove2me | Theorems.hex_ff.hex_6b.Thm_SoficGroups_SourceGeneratedWordCrossing_mem_partitionWordCrossing_univ
-- name    : SoficGroups.SourceGeneratedWordCrossing.mem_partitionWordCrossing_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:29.358829+00:00
-- url     : https://prove2.me/theorems/ff6b59ea-d9d2-42ab-9196-17f4700e74f7
-- title:
--   SoficGroups.SourceGeneratedWordCrossing.mem_partitionWordCrossing_univ
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.SourceGeneratedWordCrossing
open Filter Topology
open scoped BigOperators

theorem SoficGroups.SourceGeneratedWordCrossing.mem_partitionWordCrossing_univ
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V))
    (p : Equiv.Perm V) (x : V) :
    x ∈ SoficGroups.partitionWordCrossing Q p ↔
      Q.part x ≠ Q.part (p x) := by sorry
