-- Prove2me | Theorems.hex_e0.hex_59.Thm_GlobalTheory_ExportSeries_univCoef_eq
-- name    : GlobalTheory.ExportSeries.univCoef_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:39:11.117757+00:00
-- url     : https://prove2.me/theorems/e059402e-0911-45cd-932c-90b881cc7631
-- title:
--   Export Series: univ Coef eq
-- statement:
--   The Export Series construction uses the univ Coef eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L156-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/UnivOfNotLinearIndependent.lean#L156-L183

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.IndefR.Datum
open GlobalTheory GlobalTheory.ExportSeries
variable {k : Type} [Field k] {r n : ℕ}
variable [Finite k] {C : Type} [AddCommGroup C]

theorem GlobalTheory.ExportSeries.univCoef_eq (β : DetBases k r n) (κ : kˣ →* Multiplicative C) (c : C) (y : Matrix (Fin r) (Fin n) k) :
    univCoef β κ c y = ((Nat.card k : ℚ) ^ (r * (n - r)))⁻¹ *
      Nat.card {U : Planes k r n // ∃ u : kˣ, (u : k) = dU β U y ∧ Multiplicative.toAdd (κ u) = c} := by sorry
