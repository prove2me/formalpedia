-- Prove2me | Definitions.hex_ac.hex_2b.Def_BorelGraphMissionCore
-- name    : BorelGraphMissionCore
-- status  : Definition
-- author  : @username
-- created : 2026-12-07T08:12:20.603177+00:00
-- url     : https://prove2.me/theorems/ac2be6f9-b9f6-594c-83f8-cdde215fad73
-- title:
--   Borel digraphs, vertex colorings and directed reachability
-- statement:
--   The common model of loopless digraphs, proper colorings, directed paths, kernels and quasi-kernels.
-- source:
--   Ruijun Wang, Borel Kernels in Borel Directed Graphs (supplied manuscript), §2; Ruijun Wang, A subquadratic bound for Borel coloring of digraphs of bounded out-degree (supplied manuscript), §2

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances



set_option autoImplicit false

namespace BorelGraphMission

universe u v


structure Digraph (X : Type u) where
  Arc : X → X → Prop
  loopless : ∀ x : X, ¬ Arc x x

namespace Digraph

variable {X : Type u} (D : Digraph X)


def Adj (x y : X) : Prop := D.Arc x y ∨ D.Arc y x

def IsBorel [MeasurableSpace X] : Prop :=
  MeasurableSet {z : X × X | D.Arc z.1 z.2}

def IsLocallyCountable : Prop :=
  ∀ x : X, {y : X | D.Adj x y}.Countable


def OutdegreeLE (n : ℕ) : Prop :=
  ∀ x : X, {y : X | D.Arc x y}.encard ≤ (n : ℕ∞)


def HasColoringWith [MeasurableSpace X] (A : Type v) : Prop :=
  ∃ c : X → A, (∀ a : A, MeasurableSet (c ⁻¹' {a})) ∧
    ∀ x y : X, D.Arc x y → c x ≠ c y

def HasColoring [MeasurableSpace X] (k : ℕ) : Prop := D.HasColoringWith (Fin k)

def FinitelyColorable [MeasurableSpace X] : Prop := ∃ k : ℕ, D.HasColoring k

def induce (S : Set X) : Digraph S where
  Arc x y := D.Arc x.val y.val
  loopless x := D.loopless x.val

def IsIndependent (S : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ S → y ∈ S → ¬ D.Arc x y


def ReachesWithin (x : X) (S : Set X) (n : ℕ) : Prop :=
  ∃ l : ℕ, l ≤ n ∧ ∃ w : Fin (l + 1) → X,
    Function.Injective w ∧ w 0 = x ∧ w (Fin.last l) ∈ S ∧
      ∀ i : Fin l, D.Arc (w i.castSucc) (w i.succ)

def Reaches (x : X) (S : Set X) : Prop := ∃ n : ℕ, D.ReachesWithin x S n

def IsKernel (S : Set X) : Prop :=
  D.IsIndependent S ∧ ∀ x : X, D.ReachesWithin x S 1

def IsQuasiKernel (S : Set X) : Prop :=
  D.IsIndependent S ∧ ∀ x : X, D.ReachesWithin x S 2

end Digraph


def mapDigraph {X : Type u} {n : ℕ} (f : Fin n → X → X) : Digraph X where
  Arc x y := x ≠ y ∧ ∃ i : Fin n, f i x = y
  loopless _ h := h.1 rfl

end BorelGraphMission


