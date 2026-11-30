-- Prove2me | Theorems.hex_ff.hex_2f.Thm_GlobalTheory_ExpWeight_OrdBelow_mul
-- name    : GlobalTheory.ExpWeight.OrdBelow.mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:59:09.605697+00:00
-- url     : https://prove2.me/theorems/ff2f473f-208c-55a3-a458-4cfac6cde2c6
-- title:
--   Ord Below: mul
-- statement:
--   The Ord Below construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OrdGeOfLgSumEqLinear.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OrdGeOfLgSumEqLinear.lean#L18-L40

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_60.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrdGeOfLgSumEqLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
open GlobalTheory GlobalTheory.ExpWeight
open MvPowerSeries
variable {C : Type} [Field C] {M : ℕ}

theorem GlobalTheory.ExpWeight.OrdBelow.mul {v : AddValuation C (WithTop ℝ)} {ρ : ℝ} {D : ℕ}
    {g h : MvPowerSeries (Fin M) C} {r s : ℝ} (hg0 : constantCoeff g = 0)
    (hh0 : constantCoeff h = 0) (hg : OrdBelow v ρ D g r) (hh : OrdBelow v ρ D h s) :
    OrdBelow v ρ (D + 1) (g * h) (r + s) := by sorry
