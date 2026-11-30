-- Prove2me | Theorems.hex_dc.hex_5c.Thm_GlobalTheory_T_closedSubgroupBessel_haar_finite_compact_pos_open
-- name    : GlobalTheory.T.closedSubgroupBessel_haar_finite_compact_pos_open
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:11.057726+00:00
-- url     : https://prove2.me/theorems/dc5c936f-39e6-436d-8e2e-66b861b8fcc6
-- title:
--   T: closed Subgroup Bessel haar finite compact pos open
-- statement:
--   The T construction uses the closed Subgroup Bessel haar finite compact pos open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_50.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpen
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.closedSubgroupBessel_haar_finite_compact_pos_open : ∀ (k r : ℕ) (S : Set (Mat k r)) (μ : Measure (Mt k r)), IsClosedSub k r S → IsHaarOn S μ → (∀ C : Set (Mt k r), IsCompact C → μ C < ⊤) ∧ (∀ U : Set (Mt k r), IsOpen U → (∃ x ∈ U, Matrix.of x ∈ S) → 0 < μ U) := by sorry
