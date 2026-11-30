-- Prove2me | Theorems.hex_f7.hex_fd.Thm_Auto_aux_orthogonalDomination_coordinate_second
-- name    : Auto.aux_orthogonalDomination_coordinate_second
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:50:19.602317+00:00
-- url     : https://prove2.me/theorems/f7fd5299-0e9b-5ded-b38b-38f124b207f5
-- title:
--   Auto: aux orthogonal Domination coordinate second
-- statement:
--   Source label `Auto.orthogonalDomination`; auxiliary for
--    `orthogonalDomination`, giving
--   the second coordinate estimate in the oriented orthonormal basis.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7130-L7159
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7130-L7159

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_orthogonalDomination_coordinate_second
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (α₀ α₁ x : E)
    (hα₀ : ‖α₀‖ = 1) :
    |inner ℝ x (o.rightAngleRotation α₁)| ≤
      |inner ℝ α₀ (o.rightAngleRotation α₁)| * |inner ℝ x α₀| +
        |inner ℝ α₀ α₁| * |inner ℝ x (o.rightAngleRotation α₀)| := by sorry
