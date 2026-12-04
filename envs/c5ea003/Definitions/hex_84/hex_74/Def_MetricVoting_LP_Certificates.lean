-- Prove2me | Definitions.hex_84.hex_74.Def_MetricVoting_LP_Certificates
-- name    : MetricVoting_LP_Certificates
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:34.855938+00:00
-- url     : https://prove2.me/theorems/8474c43e-38e3-5b40-b896-f74918ade6b7
-- title:
--   Checkable LP certificates over the rationals
-- statement:
--   This module gives two finite, executable certificate layers used by the
--   paper's LP computation claim:

import Definitions.hex_07.hex_7a.Def_MetricVoting_LP_FourierMotzkin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Checkable LP certificates over the rationals

This module gives two finite, executable certificate layers used by the
paper's LP computation claim:

* active-basis enumeration for all feasible points having a nonsingular
  active basis;
* recession-ray certificates for objective unboundedness.

Every returned object is checked against the original rational constraints.
-/

set_option autoImplicit false

namespace MetricVoting.LP.Certificates

open scoped BigOperators Matrix
open FourierMotzkin

section ActiveBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The square coefficient matrix selected by an ordered active basis. -/
def basisMatrix (s : ι → Constraint n) (b : Fin n → ι) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun i j ↦ (s (b i)).coeff j

/-- Right-hand side selected by an ordered active basis. -/
def basisRhs (s : ι → Constraint n) (b : Fin n → ι) : Fin n → ℚ :=
  fun i ↦ (s (b i)).rhs

/-- The unique intersection candidate of a square subsystem.  Singular
bases are subsequently discarded. -/
def basisCandidate (s : ι → Constraint n) (b : Fin n → ι) : Fin n → ℚ :=
  fun j ↦ (basisMatrix s b).cramer (basisRhs s b) j /
    (basisMatrix s b).det

/-- Feasibility of a concrete rational point. -/
def IsFeasiblePoint (s : ι → Constraint n) (x : Fin n → ℚ) : Prop :=
  ∀ i, (s i).Holds x

/-- Commutative Boolean fold over a finite set. -/
def allBool {α : Type*} (t : Finset α) (p : α → Bool) : Bool :=
  t.fold Bool.and true p

theorem allBool_eq_true_iff {α : Type*} (t : Finset α) (p : α → Bool) :
    allBool t p = true ↔ ∀ a ∈ t, p a = true := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [allBool]
  | @insert a t ha ih =>
      rw [allBool, Finset.fold_insert ha]
      change (p a && allBool t p) = true ↔ _
      rw [Bool.and_eq_true, ih]
      simp

/-- Executable Boolean check for feasibility of a concrete rational point. -/
def isFeasiblePointBool (s : ι → Constraint n) (x : Fin n → ℚ) : Bool :=
  allBool Finset.univ fun i ↦ decide ((s i).eval x ≤ (s i).rhs)

theorem isFeasiblePointBool_eq_true_iff
    (s : ι → Constraint n) (x : Fin n → ℚ) :
    isFeasiblePointBool s x = true ↔ IsFeasiblePoint s x := by
  rw [isFeasiblePointBool, allBool_eq_true_iff]
  simp [IsFeasiblePoint, Constraint.Holds]

/-- A feasible point equipped with a nonsingular active basis. -/
def HasNonsingularActiveBasis
    (s : ι → Constraint n) (x : Fin n → ℚ) : Prop :=
  ∃ b : Fin n → ι,
    (basisMatrix s b).det ≠ 0 ∧ IsFeasiblePoint s x ∧
      ∀ i, (s (b i)).eval x = (s (b i)).rhs

/-- Finite active-basis enumeration.  A basis is retained only when its
determinant is nonzero and its computed intersection satisfies every row. -/
def enumerateActiveBasisPoints
    (s : ι → Constraint n) : Finset (Fin n → ℚ) :=
  (Finset.univ.filter fun b : Fin n → ι ↦
      decide ((basisMatrix s b).det ≠ 0) &&
        isFeasiblePointBool s (basisCandidate s b)).image
    (basisCandidate s)

theorem basisMatrix_mulVec_candidate
    (s : ι → Constraint n) (b : Fin n → ι)
    (hdet : (basisMatrix s b).det ≠ 0) :
    basisMatrix s b *ᵥ basisCandidate s b = basisRhs s b := by
  let A := basisMatrix s b
  let rhs := basisRhs s b
  have hcand : basisCandidate s b =
      (A.det)⁻¹ • A.cramer rhs := by
    funext j
    simp [basisCandidate, A, rhs, div_eq_mul_inv, mul_comm]
  rw [hcand, Matrix.mulVec_smul, Matrix.mulVec_cramer]
  ext i
  simp [hdet, A, rhs]

theorem basisCandidate_active
    (s : ι → Constraint n) (b : Fin n → ι)
    (hdet : (basisMatrix s b).det ≠ 0) (i : Fin n) :
    (s (b i)).eval (basisCandidate s b) = (s (b i)).rhs := by
  have h := congrFun (basisMatrix_mulVec_candidate s b hdet) i
  simpa [basisMatrix, basisRhs, Constraint.eval, Matrix.mulVec] using h

theorem eq_basisCandidate_of_active
    (s : ι → Constraint n) (b : Fin n → ι)
    (hdet : (basisMatrix s b).det ≠ 0)
    (x : Fin n → ℚ)
    (hactive : ∀ i, (s (b i)).eval x = (s (b i)).rhs) :
    x = basisCandidate s b := by
  have hAx : basisMatrix s b *ᵥ x = basisRhs s b := by
    funext i
    simpa [basisMatrix, basisRhs, Constraint.eval, Matrix.mulVec] using hactive i
  have hAc := basisMatrix_mulVec_candidate s b hdet
  have hunit : IsUnit (basisMatrix s b).det :=
    isUnit_iff_ne_zero.mpr hdet
  calc
    x = (1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ x := by simp
    _ = ((basisMatrix s b)⁻¹ * basisMatrix s b) *ᵥ x := by
      rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (basisMatrix s b)⁻¹ *ᵥ (basisMatrix s b *ᵥ x) := by
      rw [Matrix.mulVec_mulVec]
    _ = (basisMatrix s b)⁻¹ *ᵥ
        (basisMatrix s b *ᵥ basisCandidate s b) := by rw [hAx, hAc]
    _ = ((basisMatrix s b)⁻¹ * basisMatrix s b) *ᵥ
        basisCandidate s b := by rw [Matrix.mulVec_mulVec]
    _ = basisCandidate s b := by
      rw [Matrix.nonsing_inv_mul _ hunit]
      simp

/-- Exact completeness statement for active-basis enumeration: its output is
precisely the feasible points possessing a nonsingular active basis. -/
theorem mem_enumerateActiveBasisPoints_iff
    (s : ι → Constraint n) (x : Fin n → ℚ) :
    x ∈ enumerateActiveBasisPoints s ↔ HasNonsingularActiveBasis s x := by
  classical
  constructor
  · intro hx
    rw [enumerateActiveBasisPoints] at hx
    rcases Finset.mem_image.1 hx with ⟨b, hb, rfl⟩
    have hb' := Finset.mem_filter.1 hb
    have haccepted := hb'.2
    rw [Bool.and_eq_true] at haccepted
    have hdet : (basisMatrix s b).det ≠ 0 := by
      simpa using haccepted.1
    have hfeas : IsFeasiblePoint s (basisCandidate s b) :=
      (isFeasiblePointBool_eq_true_iff s (basisCandidate s b)).1
        haccepted.2
    exact ⟨b, hdet, hfeas, basisCandidate_active s b hdet⟩
  · rintro ⟨b, hdet, hfeas, hactive⟩
    have hx : x = basisCandidate s b :=
      eq_basisCandidate_of_active s b hdet x hactive
    rw [hx]
    rw [enumerateActiveBasisPoints]
    apply Finset.mem_image.2
    refine ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, ?_⟩, rfl⟩
    rw [Bool.and_eq_true]
    constructor
    · simp [hdet]
    · apply (isFeasiblePointBool_eq_true_iff s (basisCandidate s b)).2
      simpa [← hx] using hfeas

/-- A nonsingular active basis determines its point uniquely. -/
theorem activeBasis_unique
    (s : ι → Constraint n) (b : Fin n → ι)
    (hdet : (basisMatrix s b).det ≠ 0)
    {x y : Fin n → ℚ}
    (hx : ∀ i, (s (b i)).eval x = (s (b i)).rhs)
    (hy : ∀ i, (s (b i)).eval y = (s (b i)).rhs) :
    x = y := by
  rw [eq_basisCandidate_of_active s b hdet x hx,
    eq_basisCandidate_of_active s b hdet y hy]

end ActiveBasis

section Recession

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Rational value of a linear objective. -/
def objectiveValue (objective x : Fin n → ℚ) : ℚ :=
  ∑ i, objective i * x i

/-- The objective is unbounded above on a rational linear system. -/
def UnboundedAbove (s : ι → Constraint n) (objective : Fin n → ℚ) : Prop :=
  ∀ M : ℚ, ∃ x : Fin n → ℚ,
    IsFeasiblePoint s x ∧ M ≤ objectiveValue objective x

/-- A fully checkable recession-ray certificate: `base` is feasible,
`direction` does not increase any constraint left-hand side, and it strictly
increases the objective. -/
structure RecessionRay
    (s : ι → Constraint n) (objective : Fin n → ℚ) where
  base : Fin n → ℚ
  direction : Fin n → ℚ
  base_feasible : IsFeasiblePoint s base
  recession : ∀ i, (s i).eval direction ≤ 0
  improving : 0 < objectiveValue objective direction

/-- Executable checker for a proposed base point and improving recession
direction. -/
def recessionRayBool
    (s : ι → Constraint n) (objective base direction : Fin n → ℚ) : Bool :=
  isFeasiblePointBool s base &&
    allBool Finset.univ
      (fun i ↦ decide ((s i).eval direction ≤ 0)) &&
    decide (0 < objectiveValue objective direction)

theorem recessionRayBool_eq_true_iff
    (s : ι → Constraint n) (objective base direction : Fin n → ℚ) :
    recessionRayBool s objective base direction = true ↔
      IsFeasiblePoint s base ∧
        (∀ i, (s i).eval direction ≤ 0) ∧
        0 < objectiveValue objective direction := by
  rw [recessionRayBool, Bool.and_eq_true, Bool.and_eq_true,
    isFeasiblePointBool_eq_true_iff, allBool_eq_true_iff]
  simp only [Finset.mem_univ, decide_eq_true_eq, forall_const, true_implies]
  tauto

/-- A successful Boolean check is converted into the proof-carrying
certificate consumed by the unboundedness theorem. -/
def recessionRayOfCheck
    (s : ι → Constraint n) (objective base direction : Fin n → ℚ)
    (h : recessionRayBool s objective base direction = true) :
    RecessionRay s objective := by
  obtain ⟨hbase, hdir, himprove⟩ :=
    (recessionRayBool_eq_true_iff s objective base direction).1 h
  exact
    { base := base
      direction := direction
      base_feasible := hbase
      recession := hdir
      improving := himprove }

theorem eval_add_smul
    (c : Constraint n) (x d : Fin n → ℚ) (t : ℚ) :
    c.eval (fun j ↦ x j + t * d j) = c.eval x + t * c.eval d := by
  unfold Constraint.eval
  calc
    (∑ i, c.coeff i * (x i + t * d i)) =
        ∑ i, (c.coeff i * x i + t * (c.coeff i * d i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, c.coeff i * x i) +
        ∑ i, t * (c.coeff i * d i) := Finset.sum_add_distrib
    _ = (∑ i, c.coeff i * x i) +
        t * ∑ i, c.coeff i * d i := by rw [Finset.mul_sum]

theorem objectiveValue_add_smul
    (objective x d : Fin n → ℚ) (t : ℚ) :
    objectiveValue objective (fun j ↦ x j + t * d j) =
      objectiveValue objective x + t * objectiveValue objective d := by
  unfold objectiveValue
  calc
    (∑ i, objective i * (x i + t * d i)) =
        ∑ i, (objective i * x i + t * (objective i * d i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i, objective i * x i) +
        ∑ i, t * (objective i * d i) := Finset.sum_add_distrib
    _ = (∑ i, objective i * x i) +
        t * ∑ i, objective i * d i := by rw [Finset.mul_sum]

/-- A recession-ray certificate proves unboundedness constructively. -/
theorem unboundedAbove_of_recessionRay
    (s : ι → Constraint n) (objective : Fin n → ℚ)
    (r : RecessionRay s objective) :
    UnboundedAbove s objective := by
  intro M
  let gain := objectiveValue objective r.direction
  let t : ℚ := max 0 ((M - objectiveValue objective r.base) / gain)
  let x : Fin n → ℚ := fun j ↦ r.base j + t * r.direction j
  have ht : 0 ≤ t := le_max_left _ _
  have htM : (M - objectiveValue objective r.base) / gain ≤ t :=
    le_max_right _ _
  have hgain : 0 < gain := r.improving
  refine ⟨x, ?_, ?_⟩
  · intro i
    rw [Constraint.Holds, eval_add_smul]
    have hrec := r.recession i
    have hnonpos : t * (s i).eval r.direction ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht hrec
    exact (add_le_of_nonpos_right hnonpos).trans (r.base_feasible i)
  · rw [objectiveValue_add_smul]
    have hscaled := (div_le_iff₀ hgain).1 htM
    dsimp [gain] at hscaled ⊢
    linarith

end Recession

end MetricVoting.LP.Certificates


