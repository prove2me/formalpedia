-- Prove2me | Theorems.hex_25.hex_eb.Thm_Nonadditivity_Operational_paired_power_holevoBits
-- name    : Nonadditivity.Operational.paired_power_holevoBits
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:21:42.2346+00:00
-- url     : https://prove2.me/theorems/25eb99f3-493b-5aa1-9be1-c0b7f4d2758c
-- title:
--   The Holevo information of `n+1` parallel joint uses equals that of the tensor
-- statement:
--   The Holevo information of `n+1` parallel joint uses equals that of the tensor
--   of the two blocks. The input-basis shuffle preserves every entangled signal.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Operational.lean#L100-L118

import Definitions.hex_65.hex_42.Def_CapacityGap_Operational
import Definitions.hex_53.hex_d4.Def_Nonadditivity_HolevoBits

/-! # Ordinary unassisted capacity in the regularized Holevo formulation

`FiniteQuantumChannel` packages finite nonempty input and output bases and a normalized
finite family of complex Kraus matrices. Its `chi` is in bits. Its `regularizedHolevo`
is the supremum over all positive tensor powers of the Holevo information per use.
Each block permits arbitrary input density matrices and all finite ensembles.
The coding-theorem identification with operational capacity is the HSW formula used in
the manuscript. The declarations here use its regularized Holevo side directly.
-/



open Nonadditivity
open Nonadditivity.Operational

open ActualConsequences RegularizedHolevo Channels Channels.KrausChannel
open Filter Topology













open scoped Matrix Kronecker




variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

theorem Nonadditivity.Operational.paired_power_holevoBits [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) (n : ℕ) :
    (positiveTensorPower (T.tensor S) n).holevoBits =
      ((positiveTensorPower T n).tensor (positiveTensorPower S n)).holevoBits := by sorry
