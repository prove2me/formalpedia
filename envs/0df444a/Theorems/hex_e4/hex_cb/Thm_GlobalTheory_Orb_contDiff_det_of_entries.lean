-- Prove2me | Theorems.hex_e4.hex_cb.Thm_GlobalTheory_Orb_contDiff_det_of_entries
-- name    : GlobalTheory.Orb.contDiff_det_of_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:25:51.98228+00:00
-- url     : https://prove2.me/theorems/e4cb2903-b631-5f23-962d-d21bf1b4c86e
-- title:
--   Orb: cont Diff det of entries
-- statement:
--   The Orb construction uses the cont Diff det of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMapInfFinEquivEqProd.lean#L79-L82

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Theorems.hex_42.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_hasCompactSupport_starFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.SplitWeil NumberField
open GlobalTheory.AutomorphicL2Unitary (conv starFn hasCompactSupport_starFn)
open scoped Topology ComplexConjugate ContDiff Manifold
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H X : Type} [Group H] [TopologicalSpace H] [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem GlobalTheory.Orb.contDiff_det_of_entries {n : Type} [Fintype n] [DecidableEq n] {A : X → Matrix n n ℂ}
    (h : ∀ i j, ContDiff ℝ ∞ fun y => A y i j) : ContDiff ℝ ∞ fun y => (A y).det := by sorry
