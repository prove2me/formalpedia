-- Prove2me | Theorems.hex_f5.hex_75.Thm_GlobalTheory_DegCnt_MidLayer_prod_le_relIndex
-- name    : GlobalTheory.DegCnt.MidLayer.prod_le_relIndex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:46:10.103341+00:00
-- url     : https://prove2.me/theorems/f575c3c1-c2d8-50d7-b29c-9f8211929843
-- title:
--   Mid Layer: prod le rel Index
-- statement:
--   The Mid Layer construction uses the prod le rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarInvVolumeMiddleLayerEichlerLe.lean#L150-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarInvVolumeMiddleLayerEichlerLe.lean#L150-L222

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_b9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvVolEqInfMulSupAndMono
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormTerminalDeterminantStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_62.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnramStatement
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeMiddleLayerEichlerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.MidLayer

theorem GlobalTheory.DegCnt.MidLayer.prod_le_relIndex {V W ι : Type} [AddCommGroup V] [AddCommGroup W] [LinearOrder ι]
    (f : ι → V →+ W) (P Q : ι → AddSubgroup W) (S : Finset ι) :
    ∀ A B : AddSubgroup V, B.relIndex A ≠ 0 →
      (∀ a ∈ S, ∀ y ∈ P a, ∃ x ∈ A, f a x = y ∧ ∀ b ∈ S, a < b → f b x = 0) →
      (∀ a ∈ S, ∀ x ∈ B, (∀ b ∈ S, a < b → f b x = 0) → f a x ∈ Q a) →
      (∀ a ∈ S, (Q a).relIndex (P a) ≠ 0) ∧ ∏ a ∈ S, (Q a).relIndex (P a) ≤ B.relIndex A := by sorry
