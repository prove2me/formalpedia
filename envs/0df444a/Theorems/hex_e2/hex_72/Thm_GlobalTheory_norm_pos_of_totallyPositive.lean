-- Prove2me | Theorems.hex_e2.hex_72.Thm_GlobalTheory_norm_pos_of_totallyPositive
-- name    : GlobalTheory.norm_pos_of_totallyPositive
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T12:24:29.244633+00:00
-- url     : https://prove2.me/theorems/e272f9e8-da27-43fc-9d4a-9249153c71b2
-- title:
--   Global Theory: norm pos of totally Positive
-- statement:
--   The Global Theory construction uses the norm pos of totally Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormTotallyPositiveOfTotallyPositiveNeZero.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormTotallyPositiveOfTotallyPositiveNeZero.lean#L8-L50

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTotallyPositiveOfTotallyPositiveNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.norm_pos_of_totallyPositive (E E' : Type) [Field E] [NumberField E] [Field E']
    [NumberField E'] [Algebra E E'] (a : E') (ha : a ≠ 0) (hpos : ∀ φ : E' →+* ℝ, 0 < φ a)
    (φ : E →+* ℝ) : 0 < φ (Algebra.norm E a) := by sorry
