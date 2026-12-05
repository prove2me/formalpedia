-- Prove2me | Theorems.hex_82.hex_7a.Thm_Nonadditivity_RegularizedHolevo_normalizedPowerHolevo_le
-- name    : Nonadditivity.RegularizedHolevo.normalizedPowerHolevo_le
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:13:37.686348+00:00
-- url     : https://prove2.me/theorems/827a6b98-23cb-55b9-8bc9-a7bd37665181
-- title:
--   Output dimension bounds every normalized power, with no assumed Holevo
-- statement:
--   Output dimension bounds every normalized power, with no assumed Holevo
--   superadditivity, covariance, or tensor-basis invariance.
-- source:
--   https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/RegularizedHolevo.lean#L103-L122

import Definitions.hex_fe.hex_20.Def_Nonadditivity_ActualConsequences
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_00.hex_64.Def_Nonadditivity_RegularizedHolevo
import Definitions.hex_df.hex_07.Def_Nonadditivity_Scalar
import Definitions.hex_80.hex_7c.Def_Nonadditivity_Asymptotics
import Definitions.hex_16.hex_1e.Def_Nonadditivity_HaarModel
import Definitions.hex_7b.hex_6e.Def_Nonadditivity_PositiveHolevo

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/



/-!
# Regularized Holevo supremum of actual tensor powers

`positiveTensorPower T n` is the actual Kraus tensor power with `n+1` uses.
Its first two powers are literally `T` and `T.tensor T`; no basis invariance
or assumed tensor-product information law is needed to identify them.
The supremum contains every positive integer number of uses, not a subsequence.

This is a regularized Holevo supremum. No operational coding theorem or
identification with operational classical capacity is asserted here.
-/



open Nonadditivity
open Nonadditivity.RegularizedHolevo

open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.ActualConsequences
open scoped Matrix ComplexOrder BigOperators

universe u

theorem Nonadditivity.RegularizedHolevo.normalizedPowerHolevo_le {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] [Fintype κ]
    (T : KrausChannel ι ο κ) (n : ℕ) :
    normalizedPowerHolevo T n ≤ Scalar.log2 (Fintype.card ο) := by sorry
