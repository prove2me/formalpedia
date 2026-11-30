-- Prove2me | Theorems.hex_de.hex_5d.Thm_GlobalTheory_CompactHowe_Minors_exists_isBorelVec
-- name    : GlobalTheory.CompactHowe.Minors.exists_isBorelVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:53:34.221282+00:00
-- url     : https://prove2.me/theorems/de5dbb39-4020-4cf0-9980-10947c4b6956
-- title:
--   Minors: exists is Borel Vec
-- statement:
--   The Minors construction uses the exists is Borel Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsJointHighestWeightLeadingMinorProduct.lean#L91-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsJointHighestWeightLeadingMinorProduct.lean#L91-L115

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_af.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsJointHighestWeightLeadingMinorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.Minors
variable {N n : ℕ}

theorem GlobalTheory.CompactHowe.Minors.exists_isBorelVec (hn : n ≤ N) (M : ℕ) : ∀ ν : Fin N → ℕ, (∀ b, ν b ≤ M) → Antitone ν →
    (∀ b : Fin N, n ≤ (b : ℕ) → ν b = 0) → ∃ Δ, IsBorelVec hn ν Δ := by sorry
