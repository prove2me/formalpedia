-- Prove2me | Theorems.hex_e4.hex_d7.Thm_GlobalTheory_AltCoeffPow_detE_eq
-- name    : GlobalTheory.AltCoeffPow.detE_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:25:21.119161+00:00
-- url     : https://prove2.me/theorems/e4d74376-9743-4cc9-88ad-2b7b95d575c1
-- title:
--   Alt Coeff Pow: det E eq
-- statement:
--   The Alt Coeff Pow construction uses the det E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L74-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCoefficientFormula.lean#L74-L81

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.AltCoeffPow

theorem GlobalTheory.AltCoeffPow.detE_eq {N : ℕ} (n : Fin N → ℕ) :
    detE n = ∑ σ : Equiv.Perm (Fin N), monomial (Finsupp.equivFunOnFinite.symm fun j => n (σ j))
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j, ((n (σ j)).factorial : ℝ)⁻¹) := by sorry
