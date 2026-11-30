-- Prove2me | Theorems.hex_f2.hex_57.Thm_PI_SZGW_splitZeroG_bd
-- name    : PI.SZGW.splitZeroG_bd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:17.917128+00:00
-- url     : https://prove2.me/theorems/f257114f-e05c-5592-8997-f949b83ab2bb
-- title:
--   SZGW: split Zero G bd
-- statement:
--   The SZGW construction uses the split Zero G bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean#L290-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean#L290-L303

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf

theorem PI.SZGW.splitZeroG_bd (hZS : ZpSimeq) (hZI : ZpInt) (hZC : ZcFacts) {p : ℕ} [Fact p.Prime]
    {l ex ph : PowerSeries ℂ_[p]} (hex : PowerSeries.constantCoeff ex = 0)
    (hlex : PowerSeries.subst ex l = PowerSeries.X) (hp2 : p ≠ 2)
    (hgrp : IntegralMv (add l ex (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hbi : Simeq (be l ex ph (add l ex (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (be l ex ph (Xv 0) (Xv 2) + be l ex ph (Xv 1) (Xv 2)))
    (hphi : Simeq (phAt ph (mulBy l ex (-1) (Xv ())) : MvPowerSeries Unit ℂ_[p]) (phAt ph (Xv ())))
    (a b : ℤ_[p]) (hu : IsUnit (a - b))
    (hc : Simeq (be l ex ph (mulBy l ex (zc a) (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (be l ex ph (Xv 0) (mulBy l ex (zc b) (Xv 1)))) :
    Simeq (be l ex ph (Xv 0) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) 0 ∧
      Simeq (phAt ph (Xv ()) : MvPowerSeries Unit ℂ_[p]) 0 := by sorry
