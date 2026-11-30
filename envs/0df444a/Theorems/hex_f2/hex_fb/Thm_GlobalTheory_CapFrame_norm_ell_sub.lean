-- Prove2me | Theorems.hex_f2.hex_fb.Thm_GlobalTheory_CapFrame_norm_ell_sub
-- name    : GlobalTheory.CapFrame.norm_ell_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:38:36.828132+00:00
-- url     : https://prove2.me/theorems/f2fb237e-ce36-555f-8fa6-46a382b71f6e
-- title:
--   Cap Frame: norm ell sub
-- statement:
--   The Cap Frame construction uses the norm ell sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L312-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameWConjMatrixUnits.lean#L312-L333

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}

theorem GlobalTheory.CapFrame.norm_ell_sub (hg : PI.UpqRep.IsFrameW k r z g) (a b : Fin (2 * r + k + 1)) :
    ‖ell k r z (g * Matrix.single a b 1 * g⁻¹) -
      star (ell k r z (-(Hpk k r * (g * Matrix.single a b (1 : ℂ) * g⁻¹)ᴴ * Hpk k r)))‖ =
    if b.val = a.val + 1 ∧ (b.val < r ∨ r + k < a.val) then (1 : ℝ)
    else if (a.val + 1 = r ∧ b.val = r + k) ∨ (a.val = r + k ∧ b.val = r + k + 1) then
      Real.sqrt (Tz k r z) else 0 := by sorry
