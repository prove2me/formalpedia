-- Prove2me | Theorems.hex_f1.hex_28.Thm_GlobalTheory_FlagAnti_isHomogeneous_pSum_two
-- name    : GlobalTheory.FlagAnti.isHomogeneous_pSum_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:56:37.944945+00:00
-- url     : https://prove2.me/theorems/f12807d5-2137-574f-8064-2b1b76d29566
-- title:
--   Flag Anti: is Homogeneous p Sum two
-- statement:
--   The Flag Anti construction uses the is Homogeneous p Sum two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L148-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RenameSwapAtMonomial.lean#L148-L149

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagAnti.isHomogeneous_pSum_two (τ : ι) : (pSum τ 2 : Pol ι N).IsHomogeneous 2 := by sorry
