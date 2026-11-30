-- Prove2me | Theorems.hex_de.hex_75.Thm_V7_abovePhaseTwoEnergyBound
-- name    : V7.abovePhaseTwoEnergyBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:10:29.446383+00:00
-- url     : https://prove2.me/theorems/de75cbac-0e95-4118-8706-cd81b25ba7c2
-- title:
--   V7: above Phase Two Energy Bound
-- statement:
--   The V7 construction uses the above Phase Two Energy Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L325-L343
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L325-L343

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
set_option autoImplicit true
open V7

theorem V7.abovePhaseTwoEnergyBound (p : ℝ) (hp : 2 < p)
    (n : ℕ) (hn : 1 ≤ n) (delta : ℝ) (hdelta : 0 < delta)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data)
    (hgap0 : data.oracle.value (data.q 0) -
      sInf (Set.range data.oracle.value) ≤ delta)
    (hu : data.u = Stage4AboveTwoDualPhase.plateauU p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n)
    (hdw : data.dw = Stage4AboveTwoDualPhase.plateauDw p
      (delta ^ (conjugateExponent p) / conjugateExponent p) n) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
      delta /
        (aboveGrowthConstant p *
          (delta ^ (conjugateExponent p) / conjugateExponent p) ^
            aboveBudgetExponent p *
          (n : ℝ) ^ ((p + 2) / p)) +
      (delta ^ (conjugateExponent p) / conjugateExponent p) / 2 := by sorry
