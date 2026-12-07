-- Prove2me | Theorems.hex_ff.hex_60.Thm_GlobalTheory_CompanionTheory_ParCocompact_FormHeight_exists_adelicNorm_hermPoly_le
-- name    : GlobalTheory.CompanionTheory.ParCocompact.FormHeight.exists_adelicNorm_hermPoly_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:50.103845+00:00
-- url     : https://prove2.me/theorems/ff60bd6b-7da2-5b13-b8b6-1a129484f96c
-- title:
--   Form Height: exists adelic Norm herm Poly le
-- statement:
--   The Form Height construction uses the exists adelic Norm herm Poly le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleBoundOfJointAnisotropic.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdeleBoundOfJointAnisotropic.lean#L51-L63

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
import Definitions.hex_8d.hex_c0.Def_GroundTheory_AutomorphicForms_AnisotropicUnitaryHeight
import Definitions.hex_3a.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleBoundOfJointAnisotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact GlobalTheory.CompanionTheory.ParCocompact.FormHeight
open GroundTheory.Automorphic GroundTheory.Automorphic.Anisotropic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.ParCocompact.FormHeight.exists_adelicNorm_hermPoly_le (H : Matrix (Fin n) (Fin n) E) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Fin (Bridge.dimN F E n) → AF F, Reduction.HasFiniteContent y →
      Reduction.HasFiniteContent
        (fun k => MvPolynomial.aeval y (hermPoly H (Module.finBasis F E) k)) →
      Reduction.adelicNorm (fun k => MvPolynomial.aeval y (hermPoly H (Module.finBasis F E) k)) ≤
        C * Reduction.adelicNorm y ^ 2 := by sorry
