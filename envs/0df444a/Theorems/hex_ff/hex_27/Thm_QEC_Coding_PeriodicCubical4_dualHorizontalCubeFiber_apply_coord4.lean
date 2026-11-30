-- Prove2me | Theorems.hex_ff.hex_27.Thm_QEC_Coding_PeriodicCubical4_dualHorizontalCubeFiber_apply_coord4
-- name    : QEC.Coding.PeriodicCubical4.dualHorizontalCubeFiber_apply_coord4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T03:29:37.847206+00:00
-- url     : https://prove2.me/theorems/ff277bab-3b21-4973-a079-4f1fd40dded1
-- title:
--   Periodic Cubical4: dual Horizontal Cube Fiber apply coord4
-- statement:
--   The Periodic Cubical4 construction uses the dual Horizontal Cube Fiber apply coord4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/EnergyBarrierLowerBound.lean#L966-L988
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/EnergyBarrierLowerBound.lean#L966-L988

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_25.hex_08.Def_QEC_Coding_Stabilizer_PathEnergy
import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic
variable {L : Nat} [NeZero L] [Fact (1 < L)]

theorem QEC.Coding.PeriodicCubical4.dualHorizontalCubeFiber_apply_coord4
    (z₀ w₀ x y z w : ZMod L) (v : Volume) :
    dualHorizontalCubeFiber z₀ w₀ (coord4 x y z w, v) =
      if v = .xyz ∧ z = z₀ ∧ w = w₀ then 1 else 0 := by sorry
