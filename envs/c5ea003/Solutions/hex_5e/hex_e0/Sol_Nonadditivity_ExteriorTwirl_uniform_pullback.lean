-- Prove2me | solution 1 for Nonadditivity.ExteriorTwirl.uniform_pullback
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:08.560828+00:00
-- url     : https://prove2.me/submissions/22977c57-2fca-4dec-b868-e5856361ba47

import Definitions.hex_41.hex_b4.Def_CapacityGap_ExteriorTwirl
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! Exact reduction of all masked Kraus maps to the exterior coordinates of
a fixed core, including the empty exterior. The input matrix is unrestricted. -/

open Nonadditivity
open Nonadditivity.ExteriorTwirl
open Channels
open scoped Matrix
variable {m r p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {G K T : Type*} [Fintype G] [Fintype K] [Fintype T]
    [Nonempty G] [Nonempty K] [Nonempty T] (e : G ≃ K × T)
    (u : T → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ) :
    (KrausChannel.uniformUnitary (fun g => u (e g).2)).map X =
      (KrausChannel.uniformUnitary u).map X := by
  let h (x : T) := (u x : Matrix d d ℂ) * X * (u x : Matrix d d ℂ)ᴴ
  have hc : Fintype.card G = Fintype.card K * Fintype.card T := by
    simpa using Fintype.card_congr e
  have gm : (∑ g, h (e g).2) = (Fintype.card K) • ∑ t, h t := by
    rw [e.sum_comp (fun kt => h kt.2),Fintype.sum_prod_type]
    simp
  simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, ← Finset.smul_sum]
  change _ • (∑ g, h (e g).2) = _ • ∑ t, h t
  rw [gm,hc]
  rw [← Nat.cast_smul_eq_nsmul ℂ _ _, smul_smul]
  congr 1
  push_cast
  field_simp [Fintype.card_ne_zero]
