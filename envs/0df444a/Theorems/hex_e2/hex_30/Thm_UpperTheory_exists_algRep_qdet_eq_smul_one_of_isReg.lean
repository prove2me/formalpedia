-- Prove2me | Theorems.hex_e2.hex_30.Thm_UpperTheory_exists_algRep_qdet_eq_smul_one_of_isReg
-- name    : UpperTheory.exists_algRep_qdet_eq_smul_one_of_isReg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:42:28.738484+00:00
-- url     : https://prove2.me/theorems/e2302290-135b-5ef0-bc0b-5b23f2b38d37
-- title:
--   Upper Theory: exists alg Rep qdet eq smul one of is Reg
-- statement:
--   The Upper Theory construction uses the exists alg Rep qdet eq smul one of is Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WindowBoundReduction/ExistsAlgRepQdetEqSmulOneOfIsReg.lean#L5-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WindowBoundReduction/ExistsAlgRepQdetEqSmulOneOfIsReg.lean#L5-L21

import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Definitions.hex_63.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_ExistsTens
import Definitions.hex_d0.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_ExistsAlgRepQdetEqSmulOneOfIsReg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.WeylC UpperTheory.V.Cj.R

theorem UpperTheory.exists_algRep_qdet_eq_smul_one_of_isReg :
    ∀ (E : Type) [Field E] [NumberField E] (a D : ℕ), 0 < D → ∀ (ρ : GL (Fin a) (Cinf E) →* Matrix (Fin D) (Fin D) ℂ), IsReg ρ → ∀ s : (E →+* ℂ) → ℂ → ℂ, (∀ τ u, Formalism.REAL.qdet (eOf ρ τ) u = s τ u • 1) → ∃ Ξ : AlgRep E a, ∀ τ u, Formalism.REAL.qdet (eOf Ξ.mat τ) u = s τ u • 1 := by sorry
