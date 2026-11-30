-- Prove2me | Theorems.hex_e2.hex_a8.Thm_PalomarSnapshot_dirichlet_moments
-- name    : PalomarSnapshot.dirichlet_moments
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:39:00.538821+00:00
-- url     : https://prove2.me/theorems/e2a86696-aad1-57e9-aeef-4bdd36a98b9d
-- title:
--   Palomar Snapshot: dirichlet moments
-- statement:
--   All natural mixed moments of the real Dirichlet distribution.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L116-L120
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L116-L120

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

theorem PalomarSnapshot.dirichlet_moments [Nonempty ι] {b : ι → ℝ} (hb : ∀ i, 0 < b i) (m : ι → ℕ) :
    ∫ u, (∏ i, u i ^ m i) ∂(realDirichlet b) =
      (∏ i, (ascPochhammer ℝ (m i)).eval (b i)) /
        (ascPochhammer ℝ (∑ i, m i)).eval (∑ i, b i) := by sorry
