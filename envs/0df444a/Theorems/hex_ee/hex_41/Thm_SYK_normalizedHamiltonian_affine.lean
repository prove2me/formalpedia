-- Prove2me | Theorems.hex_ee.hex_41.Thm_SYK_normalizedHamiltonian_affine
-- name    : SYK.normalizedHamiltonian_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:49.200168+00:00
-- url     : https://prove2.me/theorems/ee41c364-21b0-50d8-b50b-350d0e1f95a7
-- title:
--   SYK: normalized Hamiltonian affine
-- statement:
--   The SYK construction uses the normalized Hamiltonian affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L72-L92
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/GaussianDisorder.lean#L72-L92

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open MeasureTheory
open ProbabilityTheory
open SYK

theorem SYK.normalizedHamiltonian_affine
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (J V : CouplingSpace P.N P.q) (s : ℝ) :
    normalizedHamiltonian P M (J + s • V) =
      normalizedHamiltonian P M J +
        s • normalizedHamiltonian P M V := by sorry
