-- Prove2me | Theorems.hex_f6.hex_ae.Thm_UpperTheory_Esk_TruncationKernelLemmas_kap_pos
-- name    : UpperTheory.Esk.TruncationKernelLemmas.kap_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:18.129163+00:00
-- url     : https://prove2.me/theorems/f6ae5c98-8c9a-44de-8159-ceb1b6998f8f
-- title:
--   Truncation Kernel Lemmas: kap pos
-- statement:
--   The Truncation Kernel Lemmas construction uses the kap pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfEcut.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfEcut.lean#L16-L25

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_3e.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfEcut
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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.TruncationKernelLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.TruncationKernelLemmas.kap_pos (a z : P) (ha : a.1.im = 1 ∨ a.1.im = -1) (h : 0 < a.1.im * z.1.im) : 0 < kap a z := by sorry
