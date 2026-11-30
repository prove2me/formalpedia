-- Prove2me | Theorems.hex_e3.hex_1b.Thm_PalomarSnapshot_dirichlet_aggregation
-- name    : PalomarSnapshot.dirichlet_aggregation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:39:08.71904+00:00
-- url     : https://prove2.me/theorems/e31b1258-c8bf-597c-9001-0f85c682b334
-- title:
--   Palomar Snapshot: dirichlet aggregation
-- statement:
--   Summing coordinates in surjective blocks sums the corresponding Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L123-L127
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L123-L127

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]

theorem PalomarSnapshot.dirichlet_aggregation {κ : Type*} [Fintype κ] {q : ι → κ} (hq : Function.Surjective q)
    {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    MeasurePreserving (FunOnFinite.linearMap ℝ ℝ q)
      (realDirichlet b) (realDirichlet (FunOnFinite.linearMap ℝ ℝ q b)) := by sorry
