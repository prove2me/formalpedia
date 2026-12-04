-- Prove2me | Theorems.hex_f3.hex_0d.Thm_GlobalTheory_Hk3_SquareDiag_diag_sel
-- name    : GlobalTheory.Hk3.SquareDiag.diag_sel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:27:53.584432+00:00
-- url     : https://prove2.me/theorems/f30d0038-f8b0-57a4-ac56-c51ff14b9dfe
-- title:
--   Square Diag: diag sel
-- statement:
--   The Square Diag construction uses the diag sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompleteSquareDiagonalNegPowUniformizer.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompleteSquareDiagonalNegPowUniformizer.lean#L21-L26

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompleteSquareDiagonalNegPowUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.SquareDiag
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n' : ℕ}

theorem GlobalTheory.Hk3.SquareDiag.diag_sel (ϖ : L) (a : Fin n' → ℕ) (n : ℕ) :
    (Matrix.of (fun (i : Fin n') (j : Fin n) => if (i : ℕ) = (j : ℕ) ∧ 0 < a i then ϖ⁻¹ ^ a i else 0)) =
      (diagonal (fun i : Fin n' => ϖ⁻¹ ^ a i) : Matrix (Fin n') (Fin n') L) * (selE a n : Matrix (Fin n') (Fin n) L) := by sorry
