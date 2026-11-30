-- Prove2me | Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
-- name    : QuadrantBenchmarks20261127
-- status  : Definition
-- author  : @username
-- created : 2026-11-27T15:01:57.283063+00:00
-- url     : https://prove2.me/theorems/0cae28eb-2387-4a5d-ad76-f089dbd1b21c
-- title:
--   Benchmark relations and planar observations
-- statement:
--   The full and free shift families, Borel parity cocycles, eventual periods, and the countable and summability benchmark relations used in the comparison theorems.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript

import Definitions.hex_ab.hex_0d.Def_QuadrantComparisons20261127
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace HypersmoothCounterexamples.Comparisons

/-- The relations in the benchmark theorem, including each stated free restriction. -/
inductive BenchmarkedShift
  | triangular
  | natural (d : ℕ) (hd : 2 ≤ d)
  | cantor (d : ℕ) (hd : 2 ≤ d)
  | binary (d : ℕ) (hd : 3 ≤ d)
  | naturalFree (d : ℕ) (hd : 2 ≤ d)
  | cantorFree (d : ℕ) (hd : 2 ≤ d)
  | binaryFree (d : ℕ) (hd : 3 ≤ d)

abbrev BenchmarkedShift.Space : BenchmarkedShift → Type
  | .triangular => PlanarArrays
  | .natural d _ => Quadrant d → ℕ
  | .cantor d _ => Quadrant d → Cantor
  | .binary d _ => Quadrant d → Bool
  | .naturalFree d _ => FreeArray d ℕ
  | .cantorFree d _ => FreeArray d Cantor
  | .binaryFree d _ => BinaryFreeSpace d

instance (R : BenchmarkedShift) : MeasurableSpace R.Space := by
  cases R <;> dsimp [BenchmarkedShift.Space] <;> infer_instance

def BenchmarkedShift.rel : (R : BenchmarkedShift) → R.Space → R.Space → Prop
  | .triangular => PlanarRelation
  | .natural d _ => ShiftRel d ℕ
  | .cantor d _ => ShiftRel d Cantor
  | .binary d _ => ShiftRel d Bool
  | .naturalFree d _ => FreeShiftRel d ℕ
  | .cantorFree d _ => FreeShiftRel d Cantor
  | .binaryFree d _ => BinaryFreeRelation d

/-- Equality of countable sets of Cantor reals via their enumerations. -/
def EqualCountableSets (x y : ℕ → Cantor) : Prop :=
  Set.range x = Set.range y

/-- The summable symmetric difference relation on binary sequences. -/
def SummableSymmetricDifference (x y : Cantor) : Prop :=
  Summable (fun n : ℕ => if x n = y n then (0 : ℝ) else 1 / ((n : ℝ) + 1))

/-- Two real sequences are in the same coset modulo the null sequences. -/
def ModC0 (x y : ℕ → ℝ) : Prop :=
  Tendsto (fun n => x n - y n) atTop (𝓝 0)

/-- Two real sequences are in the same coset modulo the p-summable sequences. -/
def ModLp (p : ℝ) (x y : ℕ → ℝ) : Prop :=
  Summable (fun n => |x n - y n| ^ p)

/-- Mutual absolute continuity on the space of probability measures on Cantor space. -/
def EquivalentCantorMeasures (μ ν : ProbabilityMeasure Cantor) : Prop :=
  μ.toMeasure.AbsolutelyContinuous ν.toMeasure ∧
    ν.toMeasure.AbsolutelyContinuous μ.toMeasure

/-- An equivalence relation with a Borel graph and countable classes. -/
def IsCountableBorelRel {X : Type*} [MeasurableSpace X] (R : X → X → Prop) : Prop :=
  Equivalence R ∧ MeasurableSet {p : X × X | R p.1 p.2} ∧
    ∀ x, Set.Countable {y | R x y}

/-- A Borel acyclic graph whose connected components are the equivalence classes. -/
def IsBorelTreeable {X : Type*} [MeasurableSpace X] (R : X → X → Prop) : Prop :=
  ∃ G : SimpleGraph X, MeasurableSet {p : X × X | G.Adj p.1 p.2} ∧
    G.IsAcyclic ∧ ∀ x y, R x y ↔ G.Reachable x y

universe u

/-- The degree characterized by the universal countable Borel equivalence relation. -/
def IsUniversalCountableBorelRel {X : Type u} [MeasurableSpace X]
    (R : X → X → Prop) : Prop :=
  IsCountableBorelRel R ∧
    ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (S : Y → Y → Prop),
      IsCountableBorelRel S → BorelReducible S R

/-- The degree characterized by the universal countable treeable Borel equivalence relation. -/
def IsUniversalCountableTreeableBorelRel {X : Type u} [MeasurableSpace X]
    (R : X → X → Prop) : Prop :=
  IsCountableBorelRel R ∧ IsBorelTreeable R ∧
    ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (S : Y → Y → Prop),
      IsCountableBorelRel S → IsBorelTreeable S → BorelReducible S R

/-- The eventual periods of an array are differences of two equal forward translates. -/
def IsEventualPeriod {d : ℕ} {A : Type*} (z : Quadrant d → A) (v : Fin d → ℤ) : Prop :=
  ∃ a b : Quadrant d, forward a z = forward b z ∧
    v = fun i => (a i : ℤ) - (b i : ℤ)

/-- The natural embedding of a bit in the field of two elements. -/
def bitParity (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- A measurable parity cocycle defined on the graph of an equivalence relation. -/
def IsBorelParityCocycle {X : Type*} [MeasurableSpace X] (E : X → X → Prop)
    (c : {p : X × X // E p.1 p.2} → ZMod 2) : Prop :=
  @Measurable _ _ inferInstance ⊤ c ∧
    ∀ (x y z : X) (hxy : E x y) (hyz : E y z) (hxz : E x z),
      c ⟨(x, z), hxz⟩ = c ⟨(x, y), hxy⟩ + c ⟨(y, z), hyz⟩

end HypersmoothCounterexamples.Comparisons


