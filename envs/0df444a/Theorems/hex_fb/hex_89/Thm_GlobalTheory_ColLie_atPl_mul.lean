-- Prove2me | Theorems.hex_fb.hex_89.Thm_GlobalTheory_ColLie_atPl_mul
-- name    : GlobalTheory.ColLie.atPl_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:35:50.461949+00:00
-- url     : https://prove2.me/theorems/fb89d65c-0b4d-5eed-a32b-a5a3177329fe
-- title:
--   Col Lie: at Pl mul
-- statement:
--   The Col Lie construction uses the at Pl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockColumnSubstitutionExpOfColumnDerivation.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockColumnSubstitutionExpOfColumnDerivation.lean#L59-L64

import Mathlib
import Definitions.hex_f2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColDerApply
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_73.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralDetCharacterFockColumnSubstitutionEqZero
import Definitions.hex_68.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockColumnSubstitutionExpOfColumnDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.ColLie
open GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι]

theorem GlobalTheory.ColLie.atPl_mul {a : ℕ} (τ : ι) (A B : Matrix (Fin a) (Fin a) ℂ) :
    atPl τ (A * B) = fun σ => atPl τ A σ * atPl τ B σ := by sorry
