-- Prove2me | Theorems.hex_de.hex_cb.Thm_GlobalTheory_FlagCurve_coeff_mono_sum_pow_mul
-- name    : GlobalTheory.FlagCurve.coeff_mono_sum_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:03:19.291124+00:00
-- url     : https://prove2.me/theorems/decb94eb-42cb-5094-976c-16b7fd2b6ff0
-- title:
--   Flag Curve: coeff mono sum pow mul
-- statement:
--   The Flag Curve construction uses the coeff mono sum pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockFormCurveClassDegreeSum.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockFormCurveClassDegreeSum.lean#L69-L71

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum
import Theorems.hex_ef.hex_d8.Thm_GlobalTheory_MultinomCoeff_coeff_mono_sum_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagCurve
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.FlagCurve.coeff_mono_sum_pow_mul {σ : Type} [DecidableEq σ] (C R : Finset σ) (k : ℕ)
    (ω : MvPolynomial σ ℝ) : coeff (mono R) ((∑ s ∈ C, X s) ^ k * ω) =
      (k.factorial : ℝ) * ∑ U ∈ (R ∩ C).powersetCard k, coeff (mono (R \ U)) ω := by sorry
