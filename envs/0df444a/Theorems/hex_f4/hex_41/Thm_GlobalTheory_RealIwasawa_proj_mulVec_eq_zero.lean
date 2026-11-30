-- Prove2me | Theorems.hex_f4.hex_41.Thm_GlobalTheory_RealIwasawa_proj_mulVec_eq_zero
-- name    : GlobalTheory.RealIwasawa.proj_mulVec_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:44:14.397021+00:00
-- url     : https://prove2.me/theorems/f441b42d-e915-448a-87cd-065b001bb3ca
-- title:
--   Real Iwasawa: proj mul Vec eq zero
-- statement:
--   The Real Iwasawa construction uses the proj mul Vec eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L349-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L349-L354

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}

theorem GlobalTheory.RealIwasawa.proj_mulVec_eq_zero {W : Submodule ℂ (Fin n → ℂ)} {P : Matrix (Fin n) (Fin n) ℂ} (h0 : Pᴴ = P)
    (h1 : ∀ y, P *ᵥ y ∈ W) {z : Fin n → ℂ} (hz : ∀ x ∈ W, star x ⬝ᵥ z = 0) : P *ᵥ z = 0 := by sorry
