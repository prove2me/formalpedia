-- Prove2me | Theorems.hex_e4.hex_5c.Thm_V7_Stage4AboveTwoDualPhase_phaseTwoHorizonBound
-- name    : V7.Stage4AboveTwoDualPhase.phaseTwoHorizonBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:22:58.048223+00:00
-- url     : https://prove2.me/theorems/e45c28e6-6fd4-4f78-bc0e-bd1c5d1fa10a
-- title:
--   Stage4 Above Two Dual Phase: phase Two Horizon Bound
-- statement:
--   The Stage4 Above Two Dual Phase construction uses the phase Two Horizon Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L198-L293
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L198-L293

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
set_option autoImplicit true
open V7 V7.Stage4AboveTwoDualPhase

theorem V7.Stage4AboveTwoDualPhase.phaseTwoHorizonBound (p : ℝ) (hp : 2 < p) (delta : ℝ)
    (hdelta : 0 < delta)
    (n : ℕ)
    (hn : n = Nat.ceil ((aboveJp p / delta) ^ (p / (p + 2))))
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data)
    (hgap0 : data.oracle.value (data.q 0) -
      sInf (Set.range data.oracle.value) ≤ delta)
    (hu : data.u = plateauU p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n)
    (hdw : data.dw = plateauDw p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
        delta ^ (conjugateExponent p) / conjugateExponent p ∧
      lpNorm (conjugateExponent p)
        (data.oracle.gradient (data.q n)) ≤ delta := by sorry
