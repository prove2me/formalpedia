-- Prove2me | Theorems.hex_e8.hex_7a.Thm_GlobalTheory_UnitaryHighestWeightUnique_height_le
-- name    : GlobalTheory.UnitaryHighestWeightUnique.height_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:34:49.91548+00:00
-- url     : https://prove2.me/theorems/e87a05c1-a5b1-5590-bfc5-c62383c7a0f8
-- title:
--   Unitary Highest Weight Unique: height le
-- statement:
--   The Unitary Highest Weight Unique construction uses the height le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntertwinerOfSameHarishChandraParamUnitary.lean#L17-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntertwinerOfSameHarishChandraParamUnitary.lean#L17-L62

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_8d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLinearEquivOfIrreducibleIsHW
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.UnitaryHighestWeightUnique
open PI.UpqRep GlobalTheory.UnitaryHighestWeight
open Matrix Finset

theorem GlobalTheory.UnitaryHighestWeightUnique.height_le {n : ℕ} {ε : Fin n → Bool} {μ Λ : Fin n → ℝ}
    (h : _root_.PI.UpqRep.CDom ε μ Λ) :
    ∑ x : Fin n, ((x : ℕ) : ℝ) * Λ x ≤ ∑ x : Fin n, ((x : ℕ) : ℝ) * μ x ∧
      (∑ x : Fin n, ((x : ℕ) : ℝ) * Λ x = ∑ x : Fin n, ((x : ℕ) : ℝ) * μ x → Λ = μ) := by sorry
