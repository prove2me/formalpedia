-- Prove2me | Theorems.hex_f1.hex_bf.Thm_GlobalTheory_ThK_RealLineGrowthDerivative_foldr_lineDer_sub
-- name    : GlobalTheory.ThK.RealLineGrowthDerivative.foldr_lineDer_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:13.997998+00:00
-- url     : https://prove2.me/theorems/f1bf1e61-baa5-564b-a7f1-b9954ea1ad02
-- title:
--   Real Line Growth Derivative: foldr line Der sub
-- statement:
--   The Real Line Growth Derivative construction uses the foldr line Der sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtFoldrLineDer.lean#L109-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtFoldrLineDer.lean#L109-L122

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealLineGrowthDerivative
open GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ThK.RealLineGrowthDerivative.foldr_lineDer_sub {f₁ f₂ : GAd σ J → ℂ} (hf₁ : GlobalTheory.UAut.IsSm σ J f₁) (hf₂ : GlobalTheory.UAut.IsSm σ J f₂) (c : ℂ) :
    ∀ l : List (ℝ → GAd σ J), (∀ γ ∈ l, IsRealLine σ J γ) →
      l.foldr lineDer (fun x => f₁ x - c * f₂ x) = fun x => l.foldr lineDer f₁ x - c * l.foldr lineDer f₂ x := by sorry
