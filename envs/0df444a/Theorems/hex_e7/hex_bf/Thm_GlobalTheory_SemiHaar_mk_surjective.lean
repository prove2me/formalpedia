-- Prove2me | Theorems.hex_e7.hex_bf.Thm_GlobalTheory_SemiHaar_mk_surjective
-- name    : GlobalTheory.SemiHaar.mk_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T20:52:27.300474+00:00
-- url     : https://prove2.me/theorems/e7bf7ab7-d421-581a-8f12-afb52a3c0d36
-- title:
--   Semi Haar: mk surjective
-- statement:
--   The Semi Haar construction uses the mk surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSemiMeasOfCovolOne.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSemiMeasOfCovolOne.lean#L128-L130

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] (N : Subgroup G) (s : H →* G)
  (hnorm : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
include hnorm
omit [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.SemiHaar.mk_surjective : Surjective (mk N s) := by sorry
