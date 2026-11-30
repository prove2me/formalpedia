-- Prove2me | Theorems.hex_e9.hex_ec.Thm_LiCriterion_biconditional_rh_li_of_standard_hypotheses
-- name    : LiCriterion.biconditional_rh_li_of_standard_hypotheses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:11.478582+00:00
-- url     : https://prove2.me/theorems/e9ec2698-99b2-4e8d-a65d-6e4ef698306d
-- title:
--   Li Criterion: biconditional rh li of standard hypotheses
-- statement:
--   The existing conditional Li criterion equivalence restated against mathlib's
--   `RiemannHypothesis`.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean#L84-L90
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Lc/LiCriterion/RHBridge.lean#L84-L90

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Definitions.hex_f9.hex_83.Def_Lc_LiCriterion_RHBridge
set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion

theorem LiCriterion.biconditional_rh_li_of_standard_hypotheses
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : ∃ a : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp a * xiE1ShiftedProd s) :
    (RiemannHypothesis ↔
      (∀ n : ℕ, 0 ≤ (taylorCoeff riemannXi n).re)) := by sorry
