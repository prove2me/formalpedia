-- Prove2me | Theorems.hex_de.hex_4a.Thm_GlobalTheory_T_formPart_compl_complexPointsInOpen_eq_zero
-- name    : GlobalTheory.T.formPart_compl_complexPointsInOpen_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:13:16.856217+00:00
-- url     : https://prove2.me/theorems/de4a67e9-2213-5570-9257-9314f9d91ac3
-- title:
--   T: form Part compl complex Points In Open eq zero
-- statement:
--   The T construction uses the form Part compl complex Points In Open eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormPartComplComplexPointsInOpenEqZeroStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormPartComplComplexPointsInOpenEqZeroStatement.lean#L11-L12

import Mathlib
import Definitions.hex_be.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartComplComplexPointsInOpenEqZero
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_30.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartComplComplexPointsInOpenEqZeroStatement
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formPart_compl_complexPointsInOpen_eq_zero : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (Y : Var F) (β : (atlas Y σ).Fld) (W : Y.X.Opens), genericPoint Y.X ∈ W → ∀ s : ℤˣ, (atlas Y σ).part β s (ptsIn Y.str σ W)ᶜ = 0 := by sorry
