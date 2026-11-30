-- Prove2me | Theorems.hex_dd.hex_52.Thm_GlobalTheory_PolarU_jac_cancel
-- name    : GlobalTheory.PolarU.jac_cancel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:17:04.13146+00:00
-- url     : https://prove2.me/theorems/dd527ec4-beec-55d4-a53d-f79e89526a3d
-- title:
--   Polar U: jac cancel
-- statement:
--   The Polar U construction uses the jac cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobianActionUpperRightBlockExpCoords.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobianActionUpperRightBlockExpCoords.lean#L18-L22

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_f2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasFDerivAtOfCompImmersion
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetUnitaryMulMul
import Definitions.hex_53.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU

theorem GlobalTheory.PolarU.jac_cancel {p q : ℕ} (B : Fin p → Fin q → ℂ) (X Z : Mat p q)
    (h : NormedSpace.exp (pY B) * X * NormedSpace.exp (pY B)
      = NormedSpace.exp (pY B) * Z * NormedSpace.exp (pY B)) : X = Z := by sorry
