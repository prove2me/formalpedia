-- Prove2me | Definitions.hex_96.hex_5b.Def_BorelGraphMissionBernoulli
-- name    : BorelGraphMissionBernoulli
-- status  : Definition
-- author  : @username
-- created : 2026-12-07T08:12:57.624895+00:00
-- url     : https://prove2.me/theorems/965bcac1-444b-588a-ac38-2758a2ccce3e
-- title:
--   The free binary Bernoulli shift and its kernels
-- statement:
--   The binary shift on the free group, its free part, its positive-generator graph, and its category and measure notions.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), §2 and Theorem 5.1

import Definitions.hex_ac.hex_2b.Def_BorelGraphMissionCore
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Order



namespace BorelGraphMission

open MeasureTheory


abbrev BinaryShift (n : ℕ) := FreeGroup (Fin n) → Bool


def binaryRightShift {n : ℕ} (g : FreeGroup (Fin n)) (x : BinaryShift n) : BinaryShift n :=
  fun h => x (h * g)


def binaryFreePart (n : ℕ) : Set (BinaryShift n) :=
  {x | ∀ g : FreeGroup (Fin n), g ≠ 1 → binaryRightShift g x ≠ x}


def binaryFreeShiftDigraph (n : ℕ) : Digraph (binaryFreePart n) where
  Arc x y := ∃ i : Fin n, binaryRightShift (FreeGroup.of i) x.val = y.val
  loopless x := by
    rintro ⟨i, hi⟩
    exact x.property (FreeGroup.of i) (FreeGroup.of_ne_one i) hi


def HasBaireProperty {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ IsMeagre ((A \ U) ∪ (U \ A))


noncomputable def binaryBernoulli (n : ℕ) (base : Measure Bool) : Measure (BinaryShift n) :=
  Measure.infinitePi (fun _ : FreeGroup (Fin n) => base)


def HasBernoulliKernelAE (n : ℕ) (base : Measure Bool) : Prop :=
  ∃ K : Set (BinaryShift n), K ⊆ binaryFreePart n ∧
    NullMeasurableSet K (binaryBernoulli n base) ∧
    ∀ᵐ x ∂ binaryBernoulli n base, x ∈ binaryFreePart n →
      (x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K)










end BorelGraphMission


