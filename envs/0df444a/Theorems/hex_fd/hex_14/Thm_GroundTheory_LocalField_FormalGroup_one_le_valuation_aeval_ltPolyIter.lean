-- Prove2me | Theorems.hex_fd.hex_14.Thm_GroundTheory_LocalField_FormalGroup_one_le_valuation_aeval_ltPolyIter
-- name    : GroundTheory.LocalField.FormalGroup.one_le_valuation_aeval_ltPolyIter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:38.502523+00:00
-- url     : https://prove2.me/theorems/fd14c445-b55a-5106-aacb-5f04eab57741
-- title:
--   Formal Group: one le valuation aeval lt Poly Iter
-- statement:
--   The Formal Group construction uses the one le valuation aeval lt Poly Iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L207-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L207-L214

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.one_le_valuation_aeval_ltPolyIter (hπ : Irreducible π) (n : ℕ) {z : L}
    (hz : 1 ≤ valuation L z) :
    1 ≤ valuation L (aeval z ((ltPolyIter π n).map (algebraMap 𝒪[K] K))) := by sorry
