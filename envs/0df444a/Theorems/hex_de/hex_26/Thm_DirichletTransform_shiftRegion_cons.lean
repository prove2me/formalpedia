-- Prove2me | Theorems.hex_de.hex_26.Thm_DirichletTransform_shiftRegion_cons
-- name    : DirichletTransform.shiftRegion_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:02.242454+00:00
-- url     : https://prove2.me/theorems/de269f59-c1f7-4658-8655-fbd33faa9c7b
-- title:
--   Dirichlet Transform: shift Region cons
-- statement:
--   The Dirichlet Transform construction uses the shift Region cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L323-L343
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L323-L343

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.shiftRegion_cons (i : ι) (j : {j : ι // j ≠ i})
    (l : List {j : ι // j ≠ i}) {b : ι → ℂ} (hb : b ∈ shiftRegion i (j :: l)) :
    (b + Pi.single (j : ι) 1 - Pi.single i 1) ∈ shiftRegion i l ∧
      (b + Pi.single (j : ι) 1) ∈ shiftRegion i l := by sorry
