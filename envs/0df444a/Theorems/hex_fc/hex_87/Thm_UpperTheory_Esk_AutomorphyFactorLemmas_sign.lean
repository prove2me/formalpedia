-- Prove2me | Theorems.hex_fc.hex_87.Thm_UpperTheory_Esk_AutomorphyFactorLemmas_sign
-- name    : UpperTheory.Esk.AutomorphyFactorLemmas.sign
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:21:18.787296+00:00
-- url     : https://prove2.me/theorems/fc877973-5f67-48cd-a509-5d7117a42a5d
-- title:
--   Automorphy Factor Lemmas: sign
-- statement:
--   The Automorphy Factor Lemmas construction uses the sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorKernelAlgebraProof.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/AutomorphyFactorKernelAlgebraProof.lean#L41-L51

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_33.hex_7e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ARpowHalfSq
import Definitions.hex_87.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_BNeg
import Definitions.hex_40.hex_2d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorKernelAlgebraProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.AutomorphyFactorLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.AutomorphyFactorLemmas.sign (g : GL (Fin 2) ℝ) (z w : P) : 0 < (g • z).1.im * (g • w).1.im ↔ 0 < z.1.im * w.1.im := by sorry
