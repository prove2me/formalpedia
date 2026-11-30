-- Prove2me | Theorems.hex_fc.hex_76.Thm_GlobalTheory_SnMass_RootUniq_eq_one_of_fix
-- name    : GlobalTheory.SnMass.RootUniq.eq_one_of_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:01:40.471128+00:00
-- url     : https://prove2.me/theorems/fc769fd4-86e0-57e0-9d2f-5374a88d27ef
-- title:
--   Root Uniq: eq one of fix
-- statement:
--   The Root Uniq construction uses the eq one of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L346-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L346-L416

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

theorem GlobalTheory.SnMass.RootUniq.eq_one_of_fix {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {g c : Mat k r}
    (hg : g ∈ GG k r) (hG : Gf k r z z' g ≠ 0) (hc : c ∈ Nset k r) (h1 : c * Fm k r z = Fm k r z)
    (h2 : c * (g * Fm k r z') = g * Fm k r z') : c = 1 := by sorry
