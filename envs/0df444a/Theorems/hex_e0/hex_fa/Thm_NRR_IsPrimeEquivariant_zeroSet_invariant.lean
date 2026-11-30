-- Prove2me | Theorems.hex_e0.hex_fa.Thm_NRR_IsPrimeEquivariant_zeroSet_invariant
-- name    : NRR.IsPrimeEquivariant.zeroSet_invariant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:14:04.321138+00:00
-- url     : https://prove2.me/theorems/e0fa200b-abd1-51a6-b03f-68083bd736ed
-- title:
--   Is Prime Equivariant: zero Set invariant
-- statement:
--   The Is Prime Equivariant construction uses the zero Set invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L66-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/EquivariantMap.lean#L66-L75

import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Definitions.hex_32.hex_86.Def_NRR_PrimeModel_EquivariantMap
set_option autoImplicit true
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
variable {X Y Z P : Type*}

theorem NRR.IsPrimeEquivariant.zeroSet_invariant
    [MulAction (PrimeSymmetry hp) X]
    [Zero Y] [MulAction (PrimeSymmetry hp) Y]
    {f : X → Y} (hf : IsPrimeEquivariant (hp := hp) f)
    (hzero : ∀ g : PrimeSymmetry hp, g • (0 : Y) = 0) :
    IsPrimeInvariant (hp := hp) {x | f x = 0} := by sorry
