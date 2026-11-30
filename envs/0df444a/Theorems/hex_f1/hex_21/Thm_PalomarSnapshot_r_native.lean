-- Prove2me | Theorems.hex_f1.hex_21.Thm_PalomarSnapshot_r_native
-- name    : PalomarSnapshot.r_native
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:41:04.052839+00:00
-- url     : https://prove2.me/theorems/f12177f6-6891-5fa3-9cd1-6cac438191f1
-- title:
--   Palomar Snapshot: r native
-- statement:
--   R equals its native power average when the entire node convex hull stays in the slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L154-L157
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L154-L157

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

theorem PalomarSnapshot.r_native (t : ℂ) {b z : ι → ℂ} (hb : ∀ i, 0 < (b i).re)
    (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    regR t b z = average b z (fun w => w ^ t) := by sorry
