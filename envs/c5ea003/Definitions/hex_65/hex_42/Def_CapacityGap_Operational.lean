-- Prove2me | Definitions.hex_65.hex_42.Def_CapacityGap_Operational
-- name    : CapacityGap_Operational
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:36.422713+00:00
-- url     : https://prove2.me/theorems/65420db9-8222-5dc0-8208-56a175180b46
-- title:
--   Ordinary unassisted capacity in the regularized Holevo formulation
-- statement:
--   `FiniteQuantumChannel` packages finite nonempty input and output bases and a normalized
--   finite family of complex Kraus matrices. Its `chi` is in bits. Its `regularizedHolevo`
--   is the supremum over all positive tensor powers of the Holevo information per use.
--   Each block permits arbitrary input density matrices and all finite ensembles.
--   The coding-theorem identification with operational capacity is the HSW formula used in
--   the manuscript. The declarations here use its regularized Holevo side directly.
--
--   Parallel composition of the two underlying finite Kraus channels. One use of the blocked channel means `n+1` ordinary uses.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Operational.lean

import Definitions.hex_fe.hex_20.Def_Nonadditivity_ActualConsequences
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_00.hex_64.Def_Nonadditivity_RegularizedHolevo
import Definitions.hex_84.hex_5b.Def_Nonadditivity_HolevoRateLimit

/-! # Ordinary unassisted capacity in the regularized Holevo formulation

`FiniteQuantumChannel` packages finite nonempty input and output bases and a normalized
finite family of complex Kraus matrices. Its `chi` is in bits. Its `regularizedHolevo`
is the supremum over all positive tensor powers of the Holevo information per use.
Each block permits arbitrary input density matrices and all finite ensembles.
The coding-theorem identification with operational capacity is the HSW formula used in
the manuscript. The declarations here use its regularized Holevo side directly.
-/

noncomputable section

namespace Nonadditivity.Operational

open ActualConsequences RegularizedHolevo Channels Channels.KrausChannel
open Filter Topology

/-- Parallel composition of the two underlying finite Kraus channels. -/
def tensorChannel (T S : FiniteQuantumChannel) : FiniteQuantumChannel :=
  FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)











open scoped Matrix Kronecker

 def regroupPairs (α β : Type*) : (n : ℕ) →
    PositiveTensorIndex (α × β) n ≃ PositiveTensorIndex α n × PositiveTensorIndex β n
  | 0 => Equiv.refl _
  | n + 1 => ((regroupPairs α β n).prodCongr (Equiv.refl _)).trans
      (Equiv.prodProdProdComm _ _ _ _)

section
variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]




end







section
variable {ι ο κ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]




end

/-- One use of the blocked channel means `n+1` ordinary uses. -/
def blockChannel (T : FiniteQuantumChannel) (n : ℕ) : FiniteQuantumChannel :=
  FiniteQuantumChannel.ofKraus (positiveTensorPower T.channel n)











end Nonadditivity.Operational


