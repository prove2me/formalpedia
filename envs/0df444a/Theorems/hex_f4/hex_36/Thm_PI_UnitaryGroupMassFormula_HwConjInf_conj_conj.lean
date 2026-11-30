-- Prove2me | Theorems.hex_f4.hex_36.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conj_conj
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.conj_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:53:57.383796+00:00
-- url     : https://prove2.me/theorems/f436bfad-fddf-572d-812e-88705261c4a5
-- title:
--   Hw Conj Inf: conj conj
-- statement:
--   The Hw Conj Inf construction uses the conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/LongestElementTranspose.lean#L13-L14

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem PI.UnitaryGroupMassFormula.HwConjInf.conj_conj (τ : L →+* ℂ) : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := by sorry
