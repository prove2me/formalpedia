-- Prove2me | solution 1 for Nonadditivity.RegularizedHolevo.normalizedPowerHolevo_le
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:13:45.752608+00:00
-- url     : https://prove2.me/submissions/169e3d92-bf8c-47c8-bf98-67c5099e95ee

import Definitions.hex_fe.hex_20.Def_Nonadditivity_ActualConsequences
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_53.hex_d4.Def_Nonadditivity_HolevoBits
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Definitions.hex_00.hex_64.Def_Nonadditivity_RegularizedHolevo
import Definitions.hex_df.hex_07.Def_Nonadditivity_Scalar
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_80.hex_7c.Def_Nonadditivity_Asymptotics
import Definitions.hex_16.hex_1e.Def_Nonadditivity_HaarModel
import Definitions.hex_7b.hex_6e.Def_Nonadditivity_PositiveHolevo

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-!
# Ensembles of actual quantum states

Every average below is proved positive semidefinite and trace one. The
Holevo quantity is a supremum over normalized finite ensembles of states in
the specified output set. Entropies use natural logarithms.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]













end Nonadditivity.Entropy

namespace Nonadditivity.StateEnsembles

open Entropy
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]












































end Nonadditivity.StateEnsembles

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-! # Holevo information of concrete Kraus channels

The quantity below is defined by all finite ensembles of actual channel
outputs. The adjoint certificate theorem supplies its entropy hypotheses
from the Kraus formula, without assuming trace duality or positivity.
-/

noncomputable section

namespace Nonadditivity.Channels.KrausChannel

open Nonadditivity Entropy AdjointPurity
open scoped Matrix.Norms.L2Operator

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]

























end Nonadditivity.Channels.KrausChannel

end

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

noncomputable section

namespace Nonadditivity.RegularizedHolevo

open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.ActualConsequences
open scoped Matrix ComplexOrder BigOperators

universe u









theorem positiveTensorIndex_card (ι : Type u) [Fintype ι] (n : ℕ) :
    Fintype.card (PositiveTensorIndex ι n) = Fintype.card ι ^ (n + 1) := by
  induction n with
  | zero =>
    change Fintype.card ι = Fintype.card ι ^ 1
    rw [pow_one]
  | succ n ih =>
    change Fintype.card (PositiveTensorIndex ι n × ι) = _
    rw [Fintype.card_prod, ih]
    exact (pow_succ _ _).symm















end Nonadditivity.RegularizedHolevo

namespace Nonadditivity.ActualConsequences.FiniteQuantumChannel

open Nonadditivity.RegularizedHolevo























end Nonadditivity.ActualConsequences.FiniteQuantumChannel

namespace Nonadditivity.ActualConsequences

open Filter Topology











end Nonadditivity.ActualConsequences

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Scalar consequences of the nonadditivity construction

All logarithms in information quantities are base two. This module proves
the real-variable inequalities in the manuscript. The channel quantities
are explicit real arguments: their quantum interpretation and the unitary
existence assertion are not asserted by this module.
-/

noncomputable section

namespace Nonadditivity.Scalar





























end Nonadditivity.Scalar

end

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

theorem solution {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] [Fintype κ]
    (T : KrausChannel ι ο κ) (n : ℕ) :
    normalizedPowerHolevo T n ≤ Scalar.log2 (Fintype.card ο) := by
  have hh := (positiveTensorPower T n).holevo_le_of_output_entropy
    (fun ρ => ((positiveTensorPower T n).output ρ).vonNeumann_nonneg)
  simp only [sub_zero, positiveTensorIndex_card, Nat.cast_pow, Real.log_pow] at hh
  have hb := div_le_div_of_nonneg_right hh Scalar.log_two_pos.le
  have hb' : (positiveTensorPower T n).holevoBits ≤
      ((n + 1 : ℕ) : ℝ) * Scalar.log2 (Fintype.card ο) := by
    convert hb using 1
    unfold Scalar.log2
    ring
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold normalizedPowerHolevo
  apply (div_le_iff₀ hn).2
  simpa only [mul_comm] using hb'
