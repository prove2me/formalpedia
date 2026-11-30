-- Prove2me | Theorems.hex_e7.hex_0c.Thm_GlobalTheory_GLm_MirStep_sum_rows
-- name    : GlobalTheory.GLm.MirStep.sum_rows
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:35:41.19065+00:00
-- url     : https://prove2.me/theorems/e70c49be-a8b2-5509-bc10-265f0d4ca4c7
-- title:
--   Mir Step: sum rows
-- statement:
--   The Mir Step construction uses the sum rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L340-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicFunctionEqInducedDerivativeAddTail.lean#L340-L367

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}

theorem GlobalTheory.GLm.MirStep.sum_rows (l : Fin m) (hl : (l : ℕ) + 1 = m) (φ : (Fin m → ZMod g) → ℂ) :
    ∑ k : Gn g m, φ (Pi.single l 1 ᵥ* ((k⁻¹ : Gn g m) : Mt g m)) =
      (∑ k : Gn g m, if InMir (k : Mt g m) then (1 : ℂ) else 0) * ∑ r, if r = 0 then 0 else φ r := by sorry
