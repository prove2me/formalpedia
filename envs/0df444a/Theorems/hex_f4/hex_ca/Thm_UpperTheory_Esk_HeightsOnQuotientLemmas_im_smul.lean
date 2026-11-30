-- Prove2me | Theorems.hex_f4.hex_ca.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_im_smul
-- name    : UpperTheory.Esk.HeightsOnQuotientLemmas.im_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:08:33.731796+00:00
-- url     : https://prove2.me/theorems/f4ca4978-2176-4a6e-b88d-133237c3c283
-- title:
--   Heights On Quotient Lemmas: im smul
-- statement:
--   The Heights On Quotient Lemmas construction uses the im smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HeightsOnQuotientProof.lean#L31-L32

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)

theorem UpperTheory.Esk.HeightsOnQuotientLemmas.im_smul (g : GL (Fin 2) ℝ) (z : P) : (g • z).1.im = g.val.det * z.1.im / Complex.normSq (den g z.1) := by sorry
