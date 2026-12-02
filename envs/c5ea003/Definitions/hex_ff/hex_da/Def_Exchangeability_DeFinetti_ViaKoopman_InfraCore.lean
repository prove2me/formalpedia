-- Prove2me | Definitions.hex_ff.hex_da.Def_Exchangeability_DeFinetti_ViaKoopman_InfraCore
-- name    : Exchangeability_DeFinetti_ViaKoopman_InfraCore
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-02T15:56:54.164284+00:00
-- url     : https://prove2.me/theorems/ffda00f4-0954-5eeb-985e-2de980590d65
-- title:
--   BDD library: Exchangeability DeFinetti ViaKoopman InfraCore
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_DeFinetti_ViaKoopman_InfraCore`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Independence.Kernel.IndepFun
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Definitions.hex_99.hex_0d.Def_Exchangeability_ConditionallyIID
import Definitions.hex_66.hex_ca.Def_Exchangeability_Contractability
import Definitions.hex_d8.hex_21.Def_Exchangeability_Core
import Definitions.hex_ef.hex_5a.Def_Exchangeability_Ergodic_InvariantSigma
import Definitions.hex_4c.hex_fe.Def_Exchangeability_Ergodic_KoopmanMeanErgodic
import Definitions.hex_db.hex_80.Def_Exchangeability_Ergodic_ProjectionLemmas
import Definitions.hex_c7.hex_81.Def_Exchangeability_Ergodic_ShiftInvariantRepresentatives
import Definitions.hex_56.hex_d8.Def_Exchangeability_Ergodic_ShiftInvariantSigma
import Definitions.hex_22.hex_73.Def_Exchangeability_PathSpace_CylinderHelpers
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift
import Definitions.hex_aa.hex_77.Def_Exchangeability_Probability_InfiniteProduct
import Definitions.hex_b9.hex_0f.Def_Exchangeability_Tail_TailSigma
import Definitions.hex_79.hex_90.Def_Exchangeability_Util_StrictMono

set_option autoImplicit true


namespace BigOperators
end BigOperators
namespace Exchangeability.Ergodic
end Exchangeability.Ergodic
namespace Exchangeability.PathSpace
end Exchangeability.PathSpace
namespace Filter
end Filter
namespace MeasureTheory
end MeasureTheory
namespace ProbabilityTheory
end ProbabilityTheory
namespace RealInnerProductSpace
end RealInnerProductSpace
namespace Topology
end Topology
open Filter MeasureTheory
open MeasureTheory Filter Topology ProbabilityTheory
open Exchangeability.Ergodic
open Exchangeability.PathSpace
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [MeasurableSpace α]
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'} {g : Ω' → Ω}

/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/


/-! # Core Infrastructure for ViaKoopman Proof

This file contains foundational infrastructure for the Koopman-based de Finetti proof:
- Reusable micro-lemmas
- Lp coercion lemmas
- Two-sided natural extension infrastructure (Ωℤ, shiftℤ)
- NaturalExtensionData structure
- Helper lemmas for shift operations
- Instance-locking shims for conditional expectation

All lemmas in this file are proved (no sorries).

**Extracted from**: Infrastructure.lean (Part 1/3)
**Status**: Complete (no sorries in proofs)
-/

noncomputable section

/-! ### API compatibility aliases -/

-- NOTE: The original condIndep_of_indep_pair alias has been removed because:
-- 1. It had type errors (wrong argument order for mathlib's CondIndep)
-- 2. It was unused in this file
-- 3. The local project already has Exchangeability.Probability.CondIndep.condIndep_of_indep_pair
--    which serves a similar purpose with a different signature

/-! ### Lp coercion lemmas for measure spaces -/



namespace Exchangeability.DeFinetti.ViaKoopman



-- Short notation for shift-invariant σ-algebra (used throughout this file)

/-! ## Two-sided natural extension infrastructure -/

/-- Bi-infinite path space indexed by `ℤ`. -/
abbrev Ωℤ (α : Type*) := ℤ → α


notation "Ωℤ[" α "]" => Ωℤ α

/-- The two-sided shift on bi-infinite sequences. -/
def shiftℤ (ω : Ωℤ[α]) : Ωℤ[α] := fun n => ω (n + 1)

/-- The inverse shift on bi-infinite sequences. -/
def shiftℤInv (ω : Ωℤ[α]) : Ωℤ[α] := fun n => ω (n - 1)

/-- Restrict a bi-infinite path to its nonnegative coordinates. -/
def restrictNonneg (ω : Ωℤ[α]) : Ω[α] := fun n => ω (Int.ofNat n)





/-- Two-sided shift-invariant sets. A set is shift-invariant if it is measurable and equals its preimage under the shift. -/
def IsShiftInvariantℤ (S : Set (Ωℤ[α])) : Prop :=
  MeasurableSet S ∧ shiftℤ (α := α) ⁻¹' S = S

lemma isShiftInvariantℤ_iff (S : Set (Ωℤ[α])) :
    IsShiftInvariantℤ (α := α) S ↔
      MeasurableSet S ∧ ∀ ω, shiftℤ (α := α) ω ∈ S ↔ ω ∈ S := by
  constructor
  · intro ⟨hm, heq⟩
    exact ⟨hm, fun ω => by rw [← Set.mem_preimage, heq]⟩
  · intro ⟨hm, hiff⟩
    refine ⟨hm, Set.ext fun ω => ?_⟩
    simp only [Set.mem_preimage]
    exact hiff ω

/-- Shift-invariant σ-algebra on the two-sided path space.

This is defined directly as the sub-σ-algebra of measurable shift-invariant sets.
-/
@[reducible] def shiftInvariantSigmaℤ : MeasurableSpace (Ωℤ[α]) where
  MeasurableSet' := fun s => IsShiftInvariantℤ (α := α) s
  measurableSet_empty := by
    refine ⟨MeasurableSet.empty, ?_⟩
    simp
  measurableSet_compl := by
    intro s hs
    obtain ⟨hs_meas, hs_eq⟩ := hs
    refine ⟨hs_meas.compl, ?_⟩
    simp [Set.preimage_compl, hs_eq]
  measurableSet_iUnion := by
    intro f hf
    refine ⟨MeasurableSet.iUnion fun n => (hf n).1, ?_⟩
    simp only [Set.preimage_iUnion]
    ext ω
    simp only [Set.mem_iUnion, Set.mem_preimage]
    constructor
    · intro ⟨i, hi⟩
      use i
      -- hi : shiftℤ ω ∈ f i
      -- By (hf i), f i is shift-invariant: shiftℤ ω ∈ f i ↔ ω ∈ f i
      have := isShiftInvariantℤ_iff (f i)
      exact (this.1 (hf i)).2 ω |>.1 hi
    · intro ⟨i, hi⟩
      use i
      -- hi : ω ∈ f i
      -- By (hf i), f i is shift-invariant: shiftℤ ω ∈ f i ↔ ω ∈ f i
      have := isShiftInvariantℤ_iff (f i)
      exact (this.1 (hf i)).2 ω |>.2 hi

/-- The shift-invariant σ-algebra is a sub-σ-algebra of the product σ-algebra. -/
lemma shiftInvariantSigmaℤ_le :
    shiftInvariantSigmaℤ (α := α) ≤ (inferInstance : MeasurableSpace (Ωℤ[α])) := by
  intro s hs
  exact hs.1

/-- Data describing the natural two-sided extension of a one-sided stationary process. -/
structure NaturalExtensionData (μ : Measure (Ω[α])) where
  /-- The two-sided extension measure on bi-infinite path space. -/
  μhat : Measure (Ωℤ[α])
  μhat_isProb : IsProbabilityMeasure μhat
  shift_preserving : MeasurePreserving (shiftℤ (α := α)) μhat μhat
  shiftInv_preserving : MeasurePreserving (shiftℤInv (α := α)) μhat μhat
  restrict_pushforward :
    Measure.map (restrictNonneg (α := α)) μhat = μ

attribute [instance] NaturalExtensionData.μhat_isProb

/-! ## General infrastructure lemmas for factor maps and invariance -/

section Helpers



end Helpers



/-! ### Instance-locking shims for conditional expectation

These wrappers lock the ambient measurable space instance to prevent Lean from synthesizing
the sub-σ-algebra as the ambient instance in type class arguments. -/

namespace MeasureTheory







-- Helper lemmas for rectangle-case conditional expectation proofs

end MeasureTheory

end Exchangeability.DeFinetti.ViaKoopman


