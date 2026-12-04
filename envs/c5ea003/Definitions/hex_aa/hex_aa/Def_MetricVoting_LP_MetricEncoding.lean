-- Prove2me | Definitions.hex_aa.hex_aa.Def_MetricVoting_LP_MetricEncoding
-- name    : MetricVoting_LP_MetricEncoding
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:06:15.88749+00:00
-- url     : https://prove2.me/theorems/aaaad9b9-9c8f-5bf2-a552-38818d08428e
-- title:
--   Rational encoding of the finite metric programs
-- statement:
--   The variables and every constraint displayed in `prop:lp-computation` have
--   rational coefficients for a uniform list lottery.  This module gives the
--   concrete finite rational systems and proves that their real feasible points
--   are exactly the manuscript's normalized positive-optimum and zero-optimum
--   distance matrices.

import Definitions.hex_7b.hex_f5.Def_MetricVoting_LP_Duality
import Definitions.hex_90.hex_55.Def_MetricVoting_LP_Characterization

/-!
# Rational encoding of the finite metric programs

The variables and every constraint displayed in `prop:lp-computation` have
rational coefficients for a uniform list lottery.  This module gives the
concrete finite rational systems and proves that their real feasible points
are exactly the manuscript's normalized positive-optimum and zero-optimum
distance matrices.
-/

set_option autoImplicit false

namespace MetricVoting.LP.MetricEncoding

open scoped BigOperators
open FourierMotzkin Optimization RealOptimization

noncomputable section

universe u v

variable {V : Type u} {C : Type v}
variable [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

abbrev Node (V : Type u) (C : Type v) := V ⊕ C

/-- Number of ordered-pair distance coordinates. -/
def variableCount (V : Type u) (C : Type v) [Fintype V] [Fintype C] : ℕ :=
  Fintype.card (Node V C × Node V C)

theorem variableCount_eq_distanceVariableCount :
    variableCount V C = distanceVariableCount V C := by
  simp [variableCount, distanceVariableCount, pow_two]

/-- A fixed enumeration of the ordered-pair distance coordinates. -/
def variableEquiv :
    (Node V C × Node V C) ≃ Fin (variableCount V C) :=
  Fintype.equivFin _

/-- Read one ordered-pair distance from an encoded vector. -/
def decode (x : Fin (variableCount V C) → ℝ)
    (a b : Node V C) : ℝ :=
  x (variableEquiv (V := V) (C := C) (a, b))

/-- Encode an arbitrary real distance matrix. -/
def encode (d : Node V C → Node V C → ℝ) :
    Fin (variableCount V C) → ℝ :=
  fun i ↦ d (variableEquiv (V := V) (C := C) |>.symm i).1
    (variableEquiv (V := V) (C := C) |>.symm i).2

@[simp]
theorem decode_encode (d : Node V C → Node V C → ℝ)
    (a b : Node V C) :
    decode (encode d) a b = d a b := by
  simp [decode, encode, variableEquiv]

@[simp]
theorem encode_decode (x : Fin (variableCount V C) → ℝ) :
    encode (fun a b ↦ decode x a b) = x := by
  funext i
  exact congrArg x ((variableEquiv (V := V) (C := C)).apply_symm_apply i)

/-- Coefficient vector for `q * d(a,b)`. -/
def atomCoeff (a b : Node V C) (q : ℚ) :
    Fin (variableCount V C) → ℚ := by
  classical
  exact fun i ↦ if (variableEquiv (V := V) (C := C)).symm i = (a, b)
    then q else 0

theorem evalAs_atomCoeff (a b : Node V C) (q : ℚ)
    (x : Fin (variableCount V C) → ℝ) :
    (∑ i, (atomCoeff a b q i : ℝ) * x i) = q * decode x a b := by
  classical
  rw [Finset.sum_eq_single
    (variableEquiv (V := V) (C := C) (a, b))]
  · simp [atomCoeff, decode]
  · intro i _hi hne
    have hpair : (variableEquiv (V := V) (C := C)).symm i ≠ (a, b) := by
      intro h
      apply hne
      exact (variableEquiv (V := V) (C := C)).symm.injective
        (by simpa using h)
    simp [atomCoeff, hpair]
  · simp

/-- Sum of voter-to-candidate distance coefficients. -/
def candidateSumCoeff (c : C) : Fin (variableCount V C) → ℚ :=
  fun i ↦ ∑ voter : V,
    atomCoeff (Sum.inl voter) (Sum.inr c) 1 i

theorem evalAs_candidateSumCoeff (c : C)
    (x : Fin (variableCount V C) → ℝ) :
    (∑ i, (candidateSumCoeff c i : ℝ) * x i) =
      ∑ voter : V, decode x (Sum.inl voter) (Sum.inr c) := by
  classical
  unfold candidateSumCoeff
  push_cast
  calc
    (∑ i, (∑ voter, (atomCoeff (Sum.inl voter) (Sum.inr c) 1 i : ℝ)) * x i) =
        ∑ i, ∑ voter,
          (atomCoeff (Sum.inl voter) (Sum.inr c) 1 i : ℝ) * x i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    _ = ∑ voter, ∑ i,
          (atomCoeff (Sum.inl voter) (Sum.inr c) 1 i : ℝ) * x i :=
      Finset.sum_comm
    _ = ∑ voter, decode x (Sum.inl voter) (Sum.inr c) := by
      apply Finset.sum_congr rfl
      intro voter _
      simpa using evalAs_atomCoeff (V := V) (C := C)
        (Sum.inl voter) (Sum.inr c) 1 x

/-- Uniform-list social-cost objective coefficients. -/
def listObjectiveCoeff {K : ℕ} (L : KList K C) :
    Fin (variableCount V C) → ℚ :=
  fun i ↦ (1 / ((Fintype.card V : ℚ) * K)) *
    ∑ j : Fin K, ∑ voter : V,
      atomCoeff (Sum.inl voter) (Sum.inr (L j)) 1 i

theorem realObjectiveValue_listObjectiveCoeff {K : ℕ}
    (L : KList K C) (x : Fin (variableCount V C) → ℝ) :
    realObjectiveValue (listObjectiveCoeff (V := V) L) x =
      (1 / ((Fintype.card V : ℝ) * K)) *
        ∑ j : Fin K, ∑ voter : V,
          decode x (Sum.inl voter) (Sum.inr (L j)) := by
  classical
  unfold realObjectiveValue listObjectiveCoeff
  push_cast
  calc
    (∑ i, (1 / ((Fintype.card V : ℝ) * K) *
        ∑ j, ∑ voter,
          (atomCoeff (Sum.inl voter) (Sum.inr (L j)) 1 i : ℝ)) * x i) =
        (1 / ((Fintype.card V : ℝ) * K)) *
          ∑ i, ∑ j, ∑ voter,
            (atomCoeff (Sum.inl voter) (Sum.inr (L j)) 1 i : ℝ) * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ = (1 / ((Fintype.card V : ℝ) * K)) *
          ∑ j, ∑ voter, ∑ i,
            (atomCoeff (Sum.inl voter) (Sum.inr (L j)) 1 i : ℝ) * x i := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = (1 / ((Fintype.card V : ℝ) * K)) *
          ∑ j, ∑ voter,
            decode x (Sum.inl voter) (Sum.inr (L j)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro voter _
      simpa using evalAs_atomCoeff (V := V) (C := C)
        (Sum.inl voter) (Sum.inr (L j)) 1 x

/-- Homogeneous pseudometric and ordinal rows.  A row is present for every
ordinal triple; triples not ranked in the stated direction receive the zero
row. -/
inductive MetricRowIndex (V : Type u) (C : Type v) where
  | diagonal (x : Node V C)
  | symmetry (x y : Node V C)
  | nonnegative (x y : Node V C)
  | triangle (x y z : Node V C)
  | ordinal (voter : V) (a b : C)
deriving DecidableEq, Fintype

/-- Exact number of homogeneous pseudometric and ordinal rows before
removing duplicates or inactive ordinal rows. -/
def metricConstraintCount (V : Type u) (C : Type v)
    [Fintype V] [Fintype C] : ℕ :=
  let N := Fintype.card V + Fintype.card C
  N + 2 * N ^ 2 + N ^ 3 + Fintype.card V * Fintype.card C ^ 2

def metricRowIndexEquiv :
    MetricRowIndex V C ≃
      Node V C ⊕ (Node V C × Node V C) ⊕
        (Node V C × Node V C) ⊕
          (Node V C × Node V C × Node V C) ⊕ (V × C × C) where
  toFun
    | .diagonal x => .inl x
    | .symmetry x y => .inr (.inl (x, y))
    | .nonnegative x y => .inr (.inr (.inl (x, y)))
    | .triangle x y z => .inr (.inr (.inr (.inl (x, y, z))))
    | .ordinal voter a b => .inr (.inr (.inr (.inr (voter, a, b))))
  invFun
    | .inl x => .diagonal x
    | .inr (.inl (x, y)) => .symmetry x y
    | .inr (.inr (.inl (x, y))) => .nonnegative x y
    | .inr (.inr (.inr (.inl (x, y, z)))) => .triangle x y z
    | .inr (.inr (.inr (.inr (voter, a, b)))) => .ordinal voter a b
  left_inv i := by cases i <;> rfl
  right_inv i := by
    rcases i with x | i
    · rfl
    · rcases i with xy | i
      · rcases xy with ⟨x, y⟩
        rfl
      · rcases i with xy | i
        · rcases xy with ⟨x, y⟩
          rfl
        · rcases i with xyz | vab
          · rcases xyz with ⟨x, y, z⟩
            rfl
          · rcases vab with ⟨voter, a, b⟩
            rfl

theorem card_metricRowIndex :
    Fintype.card (MetricRowIndex V C) = metricConstraintCount V C := by
  rw [Fintype.card_congr metricRowIndexEquiv]
  simp [metricConstraintCount]
  ring

def metricRow (sigma : Profile V C) :
    MetricRowIndex V C → Constraint (variableCount V C) := by
  classical
  exact fun
  | .diagonal x =>
      { coeff := atomCoeff x x 1
        rhs := 0 }
  | .symmetry x y =>
      { coeff := fun i ↦ atomCoeff x y 1 i + atomCoeff y x (-1) i
        rhs := 0 }
  | .nonnegative x y =>
      { coeff := atomCoeff x y (-1)
        rhs := 0 }
  | .triangle x y z =>
      { coeff := fun i ↦ atomCoeff x z 1 i + atomCoeff x y (-1) i +
          atomCoeff y z (-1) i
        rhs := 0 }
  | .ordinal voter a b =>
      if sigma.RanksAbove voter a b then
        { coeff := fun i ↦
            atomCoeff (Sum.inl voter) (Sum.inr a) 1 i +
              atomCoeff (Sum.inl voter) (Sum.inr b) (-1) i
          rhs := 0 }
      else
        { coeff := fun _ ↦ 0
          rhs := 0 }

theorem metricRow_holds_iff (sigma : Profile V C)
    (x : Fin (variableCount V C) → ℝ) :
    (∀ i, HoldsAs (metricRow sigma i) x) ↔
      (∀ a, decode x a a = 0) ∧
      (∀ a b, decode x a b = decode x b a) ∧
      (∀ a b, 0 ≤ decode x a b) ∧
      (∀ a b c, decode x a c ≤ decode x a b + decode x b c) ∧
      ∀ voter a b, sigma.RanksAbove voter a b →
        decode x (Sum.inl voter) (Sum.inr a) ≤
          decode x (Sum.inl voter) (Sum.inr b) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a
      have hle := h (.diagonal a)
      have hnonneg := h (.nonnegative a a)
      rw [HoldsAs, evalAs] at hle hnonneg
      simp only [metricRow] at hle hnonneg
      rw [evalAs_atomCoeff] at hle hnonneg
      norm_num at hle hnonneg
      linarith
    · intro a b
      have hab := h (.symmetry a b)
      have hba := h (.symmetry b a)
      rw [HoldsAs, evalAs] at hab hba
      simp only [metricRow] at hab hba
      push_cast at hab hba
      simp_rw [add_mul, Finset.sum_add_distrib, evalAs_atomCoeff] at hab hba
      norm_num at hab hba
      linarith
    · intro a b
      have hn := h (.nonnegative a b)
      rw [HoldsAs, evalAs] at hn
      simp only [metricRow] at hn
      rw [evalAs_atomCoeff] at hn
      norm_num at hn
      linarith
    · intro a b c
      have ht := h (.triangle a b c)
      rw [HoldsAs, evalAs] at ht
      simp only [metricRow] at ht
      push_cast at ht
      simp_rw [add_mul, Finset.sum_add_distrib, evalAs_atomCoeff] at ht
      norm_num at ht
      linarith
    · intro voter a b hrank
      have ho := h (.ordinal voter a b)
      rw [HoldsAs, evalAs] at ho
      simp only [metricRow, if_pos hrank] at ho
      push_cast at ho
      simp_rw [add_mul, Finset.sum_add_distrib, evalAs_atomCoeff] at ho
      norm_num at ho
      linarith
  · rintro ⟨hdiag, hsymm, hnonneg, htriangle, hordinal⟩ i
    rcases i with a | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨voter, a, b⟩
    · rw [HoldsAs, evalAs]
      simp only [metricRow]
      rw [evalAs_atomCoeff]
      simpa using (hdiag a).le
    · rw [HoldsAs, evalAs]
      simp only [metricRow]
      push_cast
      simp_rw [add_mul, Finset.sum_add_distrib, evalAs_atomCoeff]
      norm_num
      linarith [hsymm a b]
    · rw [HoldsAs, evalAs]
      simp only [metricRow]
      rw [evalAs_atomCoeff]
      norm_num
      linarith [hnonneg a b]
    · rw [HoldsAs, evalAs]
      simp only [metricRow]
      push_cast
      simp_rw [add_mul, Finset.sum_add_distrib, evalAs_atomCoeff]
      norm_num
      linarith [htriangle a b c]
    · by_cases hrank : sigma.RanksAbove voter a b
      · rw [HoldsAs, evalAs]
        simp only [metricRow, if_pos hrank]
        push_cast
        simp_rw [add_mul, Finset.sum_add_distrib, evalAs_atomCoeff]
        norm_num
        linarith [hordinal voter a b hrank]
      · simp [HoldsAs, evalAs, metricRow, hrank]

/-- Decode a real point satisfying the homogeneous metric rows. -/
def distancePointOfRows (sigma : Profile V C)
    (x : Fin (variableCount V C) → ℝ)
    (hx : ∀ i, HoldsAs (metricRow sigma i) x) : DistancePoint sigma where
  value := decode x
  diagonal := ((metricRow_holds_iff sigma x).1 hx).1
  symmetric := ((metricRow_holds_iff sigma x).1 hx).2.1
  nonnegative := ((metricRow_holds_iff sigma x).1 hx).2.2.1
  triangle := ((metricRow_holds_iff sigma x).1 hx).2.2.2.1
  ordinal := ((metricRow_holds_iff sigma x).1 hx).2.2.2.2

@[simp]
theorem distancePointOfRows_value (sigma : Profile V C)
    (x : Fin (variableCount V C) → ℝ)
    (hx : ∀ i, HoldsAs (metricRow sigma i) x) (a b : Node V C) :
    (distancePointOfRows sigma x hx).value a b = decode x a b := by
  unfold distancePointOfRows
  rfl

/-- Encode a distance point as a real vector satisfying all homogeneous
metric rows. -/
theorem metricRows_encode_distancePoint (sigma : Profile V C)
    (d : DistancePoint sigma) :
    ∀ i, HoldsAs (metricRow sigma i) (encode d.value) := by
  apply (metricRow_holds_iff sigma (encode d.value)).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simpa using d.diagonal a
  · intro a b
    simpa using d.symmetric a b
  · intro a b
    simpa using d.nonnegative a b
  · intro a b c
    simpa using d.triangle a b c
  · intro voter a b h
    simpa using d.ordinal voter a b h

end

end MetricVoting.LP.MetricEncoding


