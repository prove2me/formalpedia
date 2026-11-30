-- Prove2me | Theorems.hex_ec.hex_13.Thm_GlobalTheory_Mom_LowVec_exists_filt_zero
-- name    : GlobalTheory.Mom.LowVec.exists_filt_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:52:13.644561+00:00
-- url     : https://prove2.me/theorems/ec136761-1794-52e4-9882-239eae88d682
-- title:
--   Low Vec: exists filt zero
-- statement:
--   The Low Vec construction uses the exists filt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHCParamOfSetup.lean#L141-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHCParamOfSetup.lean#L141-L157

import Mathlib
import Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsPeriodMapDet
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom GlobalTheory.Mom.LowVec
variable {k r : ℕ}

theorem GlobalTheory.Mom.LowVec.exists_filt_zero (hA : LowAny) (hK : LowestK) {P : Mat k r} {A : HRep k r} {μ : Fin (2 * r + k + 1) → ℝ}
    {F : Flag k r} {κ : ℝ} (hP : IsCayleyU k r (sgnCN k r) P) (hμ : IsHCParam μ) (hD : A.IsDSAt P μ) (hF : F.Ok κ)
    {B : A.H → F.W} (hB : F.Iso A B) {w : A.H} (hw : w ∈ A.iso P (lowK (sgnCN k r) μ)) :
    ∃ w₀ ∈ A.filt P μ 0, ‖w₀‖ₑ = ‖w‖ₑ ∧ ∀ Φ : (Fin (r + 1) → ℝ) → ℝ, Measurable Φ →
      A.mass F.ν B (fun g => Φ (lA k r F.z g)) w = A.mass F.ν B (fun g => Φ (lA k r F.z g)) w₀ := by sorry
