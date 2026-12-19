-- Prove2me | Theorems.hex_ec.hex_e2.Thm_UpperTheory_Esk_NormOneUnitsLemmas_pow_lN
-- name    : UpperTheory.Esk.NormOneUnitsLemmas.pow_lN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T19:14:53.710169+00:00
-- url     : https://prove2.me/theorems/ece2ea5b-8285-5794-9729-86f04cd027ac
-- title:
--   Norm One Units Lemmas: pow l N
-- statement:
--   The Norm One Units Lemmas construction uses the pow l N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfGUnit.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfGUnit.lean#L27-L37

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_e5.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfGUnit
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Sd.Wc
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.NormOneUnitsLemmas

theorem UpperTheory.Esk.NormOneUnitsLemmas.pow_lN (ν : Valuation ℂ ℝ≥0) (l : ℕ) {b : ℂ} (hb : ν b ≤ 1) (hbp : ν (b - 1) ≤ ν (l : ℂ)) :
    ∀ N : ℕ, ν (b ^ (l ^ N) - 1) ≤ ν (l : ℂ) ^ N * ν (b - 1)
  := by sorry
