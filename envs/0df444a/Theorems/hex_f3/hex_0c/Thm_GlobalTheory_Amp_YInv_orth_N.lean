-- Prove2me | Theorems.hex_f3.hex_0c.Thm_GlobalTheory_Amp_YInv_orth_N
-- name    : GlobalTheory.Amp.YInv.orth_N
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:38.074956+00:00
-- url     : https://prove2.me/theorems/f30cc03a-83eb-5cf3-bd4e-4c645590c01f
-- title:
--   YInv: orth N
-- statement:
--   The YInv construction uses the orth N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L185-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnipotentMulVecMiddleVec.lean#L185-L203

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv
variable {k r : ℕ}

theorem GlobalTheory.Amp.YInv.orth_N {n : Mat k r} (hn : n ∈ Nset k r) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (w : Fin (2 * r + k + 1) → ℂ) (M : Mat k r) (h : ∀ a, herm (Hpk k r) w (M *ᵥ fvec k r z a) = 0)
    (a : Fin (r + 1)) : herm (Hpk k r) w (M *ᵥ (n *ᵥ fvec k r z a)) = 0 := by sorry
