-- Prove2me | Theorems.hex_fb.hex_e6.Thm_GlobalTheory_NilCov_sum_coord_sq_le_hs_and_hs_le
-- name    : GlobalTheory.NilCov.sum_coord_sq_le_hs_and_hs_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:01:43.584287+00:00
-- url     : https://prove2.me/theorems/fbe6f284-7a07-58b4-ba99-1879a9f385b8
-- title:
--   Nil Cov: sum coord sq le hs and hs le
-- statement:
--   The Nil Cov construction uses the sum coord sq le hs and hs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceCoordSqSumLeHilbertSchmidtUnitaryGroup.lean#L58-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceCoordSqSumLeHilbertSchmidtUnitaryGroup.lean#L58-L92

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_0d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceCoordSqSumLeHilbertSchmidtUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCov
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.NilCov.sum_coord_sq_le_hs_and_hs_le (n d : ℕ) (ε : Fin n → Bool) (E : Fin d → Matrix (Fin n) (Fin n) ℂ)
    (hE : ∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) (hG : ∀ i, inG ε (E i)) (g : UJ ε)
    (hsp : (uMat g - 1) - Jm ε * (uMat g - 1)ᴴ * Jm ε ∈ Submodule.span ℝ (Set.range E)) :
    ∑ i, (((uMat g - 1) * (E i)ᴴ).trace).re ^ 2 ≤ hs (uMat g - 1) ∧
      hs (uMat g - 1) ≤ ∑ i, (((uMat g - 1) * (E i)ᴴ).trace).re ^ 2 + hs (uMat g - 1) ^ 2 / 4 := by sorry
