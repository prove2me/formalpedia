-- Prove2me | Theorems.hex_e0.hex_cc.Thm_NRR_PrimeConfigurationModel_referenceZeroSet_invariant
-- name    : NRR.PrimeConfigurationModel.referenceZeroSet_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:25:42.520658+00:00
-- url     : https://prove2.me/theorems/e0cc52a1-94f0-57ce-99ed-e25f529dbf9c
-- title:
--   Prime Configuration Model: reference Zero Set invariant
-- statement:
--   The Prime Configuration Model construction uses the reference Zero Set invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L67-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/Model.lean#L67-L70

import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.PrimeConfigurationModel
variable {hp : Nat.Prime p}
attribute [instance] PrimeConfigurationModel.metricSpace
  PrimeConfigurationModel.compactSpace
  PrimeConfigurationModel.nonemptyPoint
  PrimeConfigurationModel.pointAction

theorem NRR.PrimeConfigurationModel.referenceZeroSet_invariant (M : PrimeConfigurationModel hp) :
    IsPrimeInvariant (hp := hp) M.referenceZeroSet := by sorry
