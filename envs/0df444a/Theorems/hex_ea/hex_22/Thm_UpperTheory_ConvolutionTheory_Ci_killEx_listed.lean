-- Prove2me | Theorems.hex_ea.hex_22.Thm_UpperTheory_ConvolutionTheory_Ci_killEx_listed
-- name    : UpperTheory.ConvolutionTheory.Ci.killEx_listed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:46:31.782556+00:00
-- url     : https://prove2.me/theorems/ea22c12f-3814-59c0-ba1f-0e0d087622d7
-- title:
--   Ci: kill Ex listed
-- statement:
--   The Ci construction uses the kill Ex listed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/KillEx.lean#L260-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/KillEx.lean#L260-L279

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_d9.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_KillLiftSingle
import Definitions.hex_97.hex_13.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_LiftSingleAlt
import Definitions.hex_f1.hex_66.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_SubEqZeroIff
import Definitions.hex_97.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Points
import Definitions.hex_9d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PermOf
import Definitions.hex_8e.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_KillEx
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
noncomputable section
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Ci
open PositivityTheory.Rg.Fx UpperTheory.ConvolutionTheory.FX
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem UpperTheory.ConvolutionTheory.Ci.killEx_listed (hP : ParEx)
    (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F] [IsTotallyComplex E]
    (n : ℕ) (SE : Set (Pl E)) (SF : Set (Pl F)) (hS : ∀ w : Pl E, w ∈ SE ↔ w.under (𝓞 F) ∈ SF)
    (B B' : Type) [Fintype B] [Fintype B'] (b : B → Datum E n) (b' : B' → Datum F n)
    (hb : ∀ i, ∃ Λ t, (b i).Pt SE Λ t) (hb' : ∀ i, ∃ Λ t, (b' i).Pt SF Λ t)
    (L : Ix E n → ℂ) (t : Pl E → Multiset ℂ) (hc : ∀ w ∉ SE, (t w).card = n) (h : ∀ i, ¬ (b i).Pt SE (msOf L) t)
    (h' : ∀ i Λ' t', (b' i).Pt SF Λ' t' → ¬ (msOf L = bcInf Λ' ∧ ∀ w ∉ SE, t w = bcSat t' w)) :
    ∃ Φ : KF (Ix E n) (Pl E × Fin n), admitted SE Φ ∧ evK L (hval t) Φ ≠ 0 ∧ (∀ i, Kills SE Φ (b i)) ∧
      ∀ i (L' : Ix F n → ℂ) t', (b' i).Pt SF (msOf L') t' →
        evK (fun y : Ix E n => L' (y.1.comp (algebraMap F E), y.2)) (hval (bcSat t')) Φ = 0 := by sorry
