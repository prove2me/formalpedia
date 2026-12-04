-- Prove2me | Theorems.hex_e3.hex_f3.Thm_GlobalTheory_LeviCut_NablaStr_coeff_der_diag_row
-- name    : GlobalTheory.LeviCut.NablaStr.coeff_der_diag_row
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:56:34.059575+00:00
-- url     : https://prove2.me/theorems/e3f31285-d6fd-5ee2-ae34-325c8179d0fd
-- title:
--   Nabla Str: coeff der diag row
-- statement:
--   The Nabla Str construction uses the coeff der diag row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylModuleStructureGlProof.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylModuleStructureGlProof.lean#L15-L17

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylModuleStructureGlProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
open GlobalTheory.LeviCut.NablaStr

theorem GlobalTheory.LeviCut.NablaStr.coeff_der_diag_row {r n : ℕ} (a : Fin r) (f : MvPolynomial (Fin r × Fin n) ℚ) (m : Fin r × Fin n →₀ ℕ) :
    coeff m (Formalism.CohomologicalDescent.LR.der r n a a f) = ((Finsupp.weight (rowW r n) m a : ℕ) : ℚ) * coeff m f := by sorry
