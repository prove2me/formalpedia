-- Prove2me | Theorems.hex_e4.hex_c6.Thm_GlobalTheory_OmegaSplit_row_eq
-- name    : GlobalTheory.OmegaSplit.row_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:37:27.063161+00:00
-- url     : https://prove2.me/theorems/e4c610a0-7f8f-5c41-851a-48b98fa26c22
-- title:
--   Omega Split: row eq
-- statement:
--   The Omega Split construction uses the row eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryLieVolumeBallSplitBasisVector.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryLieVolumeBallSplitBasisVector.lean#L171-L174

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_56.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.OmegaSplit
variable {P Q P' Q' : ℕ}

theorem GlobalTheory.OmegaSplit.row_eq (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (X : lieU P Q) (b) :
    X.val (e none) (e (some b)) = -((sg (e none) : ℂ) * sg (e (some b))) *
      (starRingEnd ℂ) (X.val (e (some b)) (e none)) := by sorry
