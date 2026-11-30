-- Prove2me | Theorems.hex_f8.hex_6b.Thm_GlobalTheory_SnMass_RootUniq_map_lr
-- name    : GlobalTheory.SnMass.RootUniq.map_lr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:01:07.414011+00:00
-- url     : https://prove2.me/theorems/f86b2e6d-9e6b-5647-897e-97ee5eb8ac13
-- title:
--   Root Uniq: map lr
-- statement:
--   The Root Uniq construction uses the map lr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L275-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L275-L286

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}

theorem GlobalTheory.SnMass.RootUniq.map_lr {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (p : Point ℂ (r + 1)) {g a b : Mat k r}
    (ha : a ∈ Nset k r) (hb : b ∈ Nset k r) {μ : Measure (Mt k r)} {c : ℝ≥0∞}
    (h0 : μ {x | Matrix.of x ∉ Rset k r g} = 0) (h1 : μ.map (rootCoords k r z p) = c • volume) :
    (μ.map (lr a b)).map (rootCoords k r z p) = c • volume := by sorry
