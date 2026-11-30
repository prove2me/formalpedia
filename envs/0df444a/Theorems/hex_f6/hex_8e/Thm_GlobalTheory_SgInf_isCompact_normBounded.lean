-- Prove2me | Theorems.hex_f6.hex_8e.Thm_GlobalTheory_SgInf_isCompact_normBounded
-- name    : GlobalTheory.SgInf.isCompact_normBounded
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:54:35.299549+00:00
-- url     : https://prove2.me/theorems/f68e734a-02f8-507e-ad25-3c1253f41e5b
-- title:
--   Sg Inf: is Compact norm Bounded
-- statement:
--   The Sg Inf construction uses the is Compact norm Bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCompactNormBoundedBesselClosedSubgroup.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCompactNormBoundedBesselClosedSubgroup.lean#L23-L26

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_4e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf

theorem GlobalTheory.SgInf.isCompact_normBounded : ∀ (k r : ℕ) (S : Set (Mat k r)), IsClosedSub k r S →
    ∀ R : ℝ, IsCompact {g | g ∈ S ∧ opn g ≤ R} := by sorry
