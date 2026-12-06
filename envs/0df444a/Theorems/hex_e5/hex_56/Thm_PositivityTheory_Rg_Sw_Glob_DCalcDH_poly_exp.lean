-- Prove2me | Theorems.hex_e5.hex_56.Thm_PositivityTheory_Rg_Sw_Glob_DCalcDH_poly_exp
-- name    : PositivityTheory.Rg.Sw.Glob.DCalcDH.poly_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:09:30.921297+00:00
-- url     : https://prove2.me/theorems/e556091e-bab4-5c59-8a5e-90f68e90b24d
-- title:
--   DCalc DH: poly exp
-- statement:
--   The DCalc DH construction uses the poly exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcD.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcD.lean#L57-L59

import Definitions.hex_ca.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC
import Definitions.hex_b3.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_PowMulExpLeHalfExp
import Definitions.hex_3c.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcD
import Theorems.hex_ba.hex_f3.Thm_UpperTheory_Reformulated_B_P6_r23b_PositivityTheory_Rg_Sw_Glob_DCalcDH_poly_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcDH
open DCalcH DCalcBH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DCalcDH.poly_exp (N : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ N * Real.exp (-(a * x)) ≤ C * Real.exp (-(a / 2 * x)) := by sorry
