-- Prove2me | Theorems.hex_de.hex_09.Thm_GlobalTheory_HeightMeanValueBounds_height_meanVal
-- name    : GlobalTheory.HeightMeanValueBounds.height_meanVal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:35.182206+00:00
-- url     : https://prove2.me/theorems/de094de5-92d4-5d83-ace5-5dc71e4ba1f8
-- title:
--   Height Mean Value Bounds: height mean Val
-- statement:
--   The Height Mean Value Bounds construction uses the height mean Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricValueHeightBoundOfDenominatorsMeans.lean#L36-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricValueHeightBoundOfDenominatorsMeans.lean#L36-L119

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_f6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RootsOfUnityDivisibility
import Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulPowIntegral
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_b1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMinpolyCoeffZeroPowNumberFieldStatement
import Definitions.hex_63.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanInfLogNormEmbeddingEqLogNormDivStatement
import Definitions.hex_78.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationMinpolyCoeffZeroGeOfPowMulIntegralStatement
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationNormOverDegreeSmulEqAddValuationStatement
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricValueHeightBoundOfDenominatorsMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial IsDedekindDomain
open Formalism.DivisionValues (vw lw)
open GlobalTheory.FunObj.SqNum (IsMinPol meanVal_vw)
open GlobalTheory GlobalTheory.HeightMeanValueBounds
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.HeightMeanValueBounds.height_meanVal [StarRing K] [IsTotallyComplex K] (σ : K →+* ℂ) (β : ℂ) (p : K[X]) (n : ℕ → ℕ) (A B : ℝ)
    (hp : IsMinPol σ β p) (hβ : β ≠ 0) (halg : IsAlgebraic ℚ β)
    (hlow : ∀ l, l.Prime → GlobalTheory.CMVal.IntAt l ((l : ℂ) ^ ((12 * n l : ℕ) : ℤ) * β))
    (harch : Real.log |(((minpoly ℚ β).coeff 0 : ℚ) : ℝ)| ≤ (minpoly ℚ β).natDegree * (12 * A))
    (hden : ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∑ l ∈ S, (n l : ℝ) * Real.log l ≤ B) :
    (Function.support fun w : Formalism.PairingDivisionLocalBalance.Pl K => lw w * |meanVal_vw w p / 12|).Finite ∧
      ∑ᶠ w : Formalism.PairingDivisionLocalBalance.Pl K, lw w * |meanVal_vw w p / 12| ≤ A + 2 * B := by sorry
