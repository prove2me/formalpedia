-- Prove2me | Theorems.hex_e6.hex_83.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_integrable_D
-- name    : UpperTheory.Esk.DiagonalIntegrandLemmas.integrable_D
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:06:00.687168+00:00
-- url     : https://prove2.me/theorems/e68366e6-7e47-4d80-a9a3-d04079e5411b
-- title:
--   Diagonal Integrand Lemmas: integrable D
-- statement:
--   The Diagonal Integrand Lemmas construction uses the integrable D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalIntegrandVanishesProof.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalIntegrandVanishesProof.lean#L66-L70

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas

theorem UpperTheory.Esk.DiagonalIntegrandLemmas.integrable_D {A s : ℝ} (hA : A ≠ 0) (hs : 1 ≤ s) {k : ℕ} (hk : 4 ≤ k) :
    Integrable fun x => (D A s x ^ k)⁻¹ := by sorry
