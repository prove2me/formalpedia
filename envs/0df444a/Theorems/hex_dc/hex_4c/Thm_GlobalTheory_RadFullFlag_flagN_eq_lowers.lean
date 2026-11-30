-- Prove2me | Theorems.hex_dc.hex_4c.Thm_GlobalTheory_RadFullFlag_flagN_eq_lowers
-- name    : GlobalTheory.RadFullFlag.flagN_eq_lowers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:43.839208+00:00
-- url     : https://prove2.me/theorems/dc4c7732-9b0d-5425-9880-e901ba6ede7c
-- title:
--   Rad Full Flag: flag N eq lowers
-- statement:
--   The Rad Full Flag construction uses the flag N eq lowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnipotentRadicalEqLowering.lean#L23-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagUnipotentRadicalEqLowering.lean#L23-L91

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_17.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalEqLowering
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadFullFlag

theorem GlobalTheory.RadFullFlag.flagN_eq_lowers : ∀ (n a : ℕ) (ε : Fin n → Bool) (W : ℕ → Submodule ℂ (Fin n → ℂ)) (W' : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsDualFlag (Formalism.REAL.Jm ε) W (2 * a + 1) → W (2 * a + 1) = ⊤ → (∀ i : Fin (a + 1), W' i = W i) → flagN ε W' = {g | uMat g - 1 ∈ lowers W 0} := by sorry
