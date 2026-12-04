-- Prove2me | Definitions.hex_e8.hex_90.Def_MetricVoting_Upstream_MaximalExistence
-- name    : MetricVoting_Upstream_MaximalExistence
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:43:04.671402+00:00
-- url     : https://prove2.me/theorems/e890a370-3989-5f1e-ad31-8aae510b3bd0
-- title:
--   Existence of a finite maximal lottery
-- statement:
--   The finite Condorcet game is solved on the real standard simplex using
--   Sion's minimax theorem from mathlib.  This closes the equilibrium-existence
--   part of the Maximal Lottery dependency without an external game-theory axiom.

import Definitions.hex_52.hex_cd.Def_MetricVoting_Upstream_FiniteGame
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Existence of a finite maximal lottery

The finite Condorcet game is solved on the real standard simplex using
Sion's minimax theorem from mathlib.  This closes the equilibrium-existence
part of the Maximal Lottery dependency without an external game-theory axiom.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal
open Set

noncomputable section

universe u v

/-- Bilinear extension of the pairwise tournament payoff to real vectors. -/
def vectorCondorcetPayoff {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p q : C → Real) : Real :=
  ∑ a : C, p a * ∑ b : C, q b * pairwiseFraction sigma a b

/-- Linearity in the first lottery vector. -/
def vectorPayoffLeftLinear {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (q : C → Real) :
    (C → Real) →ₗ[Real] Real where
  toFun p := vectorCondorcetPayoff sigma p q
  map_add' p r := by
    unfold vectorCondorcetPayoff
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t p := by
    unfold vectorCondorcetPayoff
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    simp

/-- Linearity in the second lottery vector. -/
def vectorPayoffRightLinear {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (p : C → Real) :
    (C → Real) →ₗ[Real] Real where
  toFun q := vectorCondorcetPayoff sigma p q
  map_add' q r := by
    unfold vectorCondorcetPayoff
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' t q := by
    unfold vectorCondorcetPayoff
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      (∑ a : C, p a * ∑ b : C,
          t * q b * pairwiseFraction sigma a b) =
          ∑ a : C, p a * (t * ∑ b : C,
            q b * pairwiseFraction sigma a b) := by
            apply Finset.sum_congr rfl
            intro a _
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring
      _ = t * ∑ a : C, p a * ∑ b : C,
          q b * pairwiseFraction sigma a b := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring

@[simp]
theorem vectorPayoffLeftLinear_apply {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p q : C → Real) :
    vectorPayoffLeftLinear sigma q p = vectorCondorcetPayoff sigma p q := rfl

@[simp]
theorem vectorPayoffRightLinear_apply {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p q : C → Real) :
    vectorPayoffRightLinear sigma p q = vectorCondorcetPayoff sigma p q := rfl

/-- Convert a point of the real simplex to the project's `PMF` lottery. -/
def simplexLottery {C : Type v} [Fintype C]
    (p : stdSimplex Real C) : Lottery C :=
  PMF.ofFintype (fun c => ENNReal.ofReal (p c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [stdSimplex.sum_eq_one]
      simp
    · intro c _
      exact stdSimplex.zero_le p c)

@[simp]
theorem realMass_simplexLottery {C : Type v} [Fintype C]
    (p : stdSimplex Real C) (c : C) :
    Lottery.realMass (simplexLottery p) c = p c := by
  simp [Lottery.realMass, simplexLottery, stdSimplex.zero_le]

theorem condorcetPayoff_simplexLottery {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C)
    (p q : stdSimplex Real C) :
    condorcetPayoff sigma (simplexLottery p) (simplexLottery q) =
      vectorCondorcetPayoff sigma p q := by
  simp [condorcetPayoff, vectorCondorcetPayoff]

theorem vectorCondorcetPayoff_self {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C]
    (sigma : Profile V C) (p : stdSimplex Real C) :
    vectorCondorcetPayoff sigma p p = 1 / 2 := by
  have hsum := condorcetPayoff_add_reverse sigma
    (simplexLottery p) (simplexLottery p)
  rw [condorcetPayoff_simplexLottery] at hsum
  linarith

private theorem continuous_vector_payoff_left {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (q : C → Real) :
    Continuous (fun p : C → Real => vectorCondorcetPayoff sigma p q) := by
  exact (vectorPayoffLeftLinear sigma q).continuous_of_finiteDimensional

private theorem continuous_vector_payoff_right {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] (sigma : Profile V C) (p : C → Real) :
    Continuous (fun q : C → Real => vectorCondorcetPayoff sigma p q) := by
  exact (vectorPayoffRightLinear sigma p).continuous_of_finiteDimensional

/-- Sion saddle point for the finite Condorcet game.  The first vector is
the minimizing (defensive) strategy and the second the maximizing strategy. -/
theorem exists_condorcet_saddle {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    ∃ defensive ∈ stdSimplex Real C,
      ∃ maximal ∈ stdSimplex Real C,
        IsSaddlePointOn (stdSimplex Real C) (stdSimplex Real C)
          (fun q p => vectorCondorcetPayoff sigma p q)
          defensive maximal := by
  let X : Set (C → Real) := stdSimplex Real C
  let f : (C → Real) → (C → Real) → Real :=
    fun q p => vectorCondorcetPayoff sigma p q
  have hne : X.Nonempty := by
    classical
    let c : C := Classical.choice inferInstance
    exact ⟨Pi.single c 1, single_mem_stdSimplex Real c⟩
  have hconv : Convex Real X := convex_stdSimplex Real C
  have hcompact : IsCompact X := isCompact_stdSimplex Real C
  have hlower : ∀ p ∈ X, LowerSemicontinuousOn (fun q => f q p) X := by
    intro p _
    exact (continuous_vector_payoff_right sigma p).continuousOn.lowerSemicontinuousOn
  have hqconv : ∀ p ∈ X, QuasiconvexOn Real X (fun q => f q p) := by
    intro p _
    exact (vectorPayoffRightLinear sigma p).convexOn hconv |>.quasiconvexOn
  have hupper : ∀ q ∈ X, UpperSemicontinuousOn (fun p => f q p) X := by
    intro q _
    exact (continuous_vector_payoff_left sigma q).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ q ∈ X, QuasiconcaveOn Real X (fun p => f q p) := by
    intro q _
    exact (vectorPayoffLeftLinear sigma q).concaveOn hconv |>.quasiconcaveOn
  simpa [X, f] using
    (Sion.exists_isSaddlePointOn hne hconv hcompact hlower hqconv
      hconv hne hcompact hupper hqconc)

/-- Every finite nonempty election has a maximal lottery. -/
theorem exists_maximalLottery {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    ∃ p : Lottery C, IsMaximalLottery sigma p := by
  obtain ⟨defensive, hdef, maximal, hmax, hsaddle⟩ :=
    exists_condorcet_saddle sigma
  let defensiveS : stdSimplex Real C := ⟨defensive, hdef⟩
  let maximalS : stdSimplex Real C := ⟨maximal, hmax⟩
  have hselfDef : vectorCondorcetPayoff sigma defensive defensive = 1 / 2 := by
    simpa [defensiveS] using vectorCondorcetPayoff_self sigma defensiveS
  have hselfMax : vectorCondorcetPayoff sigma maximal maximal = 1 / 2 := by
    simpa [maximalS] using vectorCondorcetPayoff_self sigma maximalS
  have hcrossLower :
      vectorCondorcetPayoff sigma maximal defensive ≥ 1 / 2 := by
    have h := hsaddle defensive hdef defensive hdef
    dsimp at h
    linarith
  have hcrossUpper :
      vectorCondorcetPayoff sigma maximal defensive ≤ 1 / 2 := by
    have h := hsaddle maximal hmax maximal hmax
    dsimp at h
    linarith
  refine ⟨simplexLottery maximalS, ?_⟩
  intro q
  let qSimplex : stdSimplex Real C :=
    ⟨fun c => Lottery.realMass q c,
      ⟨fun c => Lottery.realMass_nonneg q c,
        Lottery.sum_realMass_eq_one q⟩⟩
  have h := hsaddle qSimplex qSimplex.2 maximal hmax
  have hvalue : vectorCondorcetPayoff sigma maximal defensive = 1 / 2 :=
    le_antisymm hcrossUpper hcrossLower
  have hq :
      1 / 2 ≤ vectorCondorcetPayoff sigma maximal qSimplex := by
    simpa [hvalue] using h
  simpa [condorcetPayoff, vectorCondorcetPayoff, qSimplex] using hq

end

end MetricVoting.Upstream


