-- Prove2me | Theorems.hex_e6.hex_9d.Thm_Auto_caseOne_distance_sqrt_q_lam
-- name    : Auto.caseOne_distance_sqrt_q_lam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:51:42.467874+00:00
-- url     : https://prove2.me/theorems/e69d5ab7-2014-5d6e-9c72-f8fddc457b61
-- title:
--   Auto: case One distance sqrt q lam
-- statement:
--   A `√2`-rescaled H scale is within the uniform case-one distance budget of `λ`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5134-L5176
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5134-L5176

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.caseOne_distance_sqrt_q_lam {a q lam : ℤ → ℝ} {d h : ℕ}
    (hq : WithinSequenceDistance a q d)
    (hlam : WithinSequenceDistance a lam (d + h)) (hlam_mem : SpacedSequence lam)
    (hone : 1 ≤ h) :
    SequenceDistance (fun j => Real.sqrt 2 * q j) lam ≤
      ((2 * (d + h) : ℕ) : WithTop ℕ) := by sorry
