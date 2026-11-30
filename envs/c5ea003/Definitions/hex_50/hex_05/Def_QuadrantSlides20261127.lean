-- Prove2me | Definitions.hex_50.hex_05.Def_QuadrantSlides20261127
-- name    : QuadrantSlides20261127
-- status  : Definition
-- author  : @username
-- created : 2026-11-27T15:02:07.490796+00:00
-- url     : https://prove2.me/theorems/5005f14b-0cfe-4115-8128-acfc39b79221
-- title:
--   Testers and independent slides for quadrant shifts
-- statement:
--   The equal-grade tester, words and overlaps, uniform slide witnesses, and the integer displacement and corridor data used to separate alphabet sizes.
-- source:
--   Two commuting maps and the failure of hypersmoothness for binary quadrant shifts, comparison manuscript

import Definitions.hex_ab.hex_0d.Def_QuadrantComparisons20261127
import Mathlib.Data.Real.Basic

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

/-- The input of the independent-slides construction consists of one increasing
enumeration per component. -/
abbrev TesterSpace (k : ℕ) := Fin k → Increasing

def slideGrade {k : ℕ} (a : Quadrant (k + 1)) : ℕ := ∑ j, a j

noncomputable def testerShift {k : ℕ} (a : Quadrant (k + 1))
    (x : TesterSpace k) : TesterSpace k :=
  fun j => increasingShift (slideGrade a - a j.succ, a j.succ) (x j)

/-- The shifts matching the two inputs must use the same total number of steps. -/
def TesterRel (k : ℕ) (x y : TesterSpace k) : Prop :=
  ∃ a b : Quadrant (k + 1), slideGrade a = slideGrade b ∧ testerShift a x = testerShift b y

def shellWord (x : Increasing) (n : ℕ) : Fin (n + 1) → ℕ :=
  fun q => planarLabel x (n - q.val, q.val)

def agreeBefore {k : ℕ} (N : ℕ) (x y : TesterSpace k) : Prop :=
  ∀ n < N, ∀ j : Fin k, shellWord (x j) n = shellWord (y j) n

/-- A positive slide changes just one component, by one overlapping window
in every shell at or beyond the cutoff. -/
def positiveSlide {k : ℕ} (N : ℕ) (j : Fin k) (x y : TesterSpace k) : Prop :=
  agreeBefore N x y ∧
  (∀ i : Fin k, i ≠ j → x i = y i) ∧
  ∀ n ≥ N, ∀ q : Fin n, shellWord (x j) n q.succ = shellWord (y j) n q.castSucc

abbrev SlideAlphabets (k : ℕ) := ℕ → Fin k → Finset ℕ

def orderedSlideAlphabets {k : ℕ} (I : SlideAlphabets k) (b : ℕ → ℕ) : Prop :=
  (∀ n j, (I n j).card = 2 * b n + 1) ∧
  ∀ (n m : ℕ) (i j : Fin k), n < m ∨ (n = m ∧ i < j) →
    ∀ x ∈ I n i, ∀ y ∈ I m j, x < y

def slideBox {k : ℕ} (I : SlideAlphabets k) : Set (TesterSpace k) :=
  {x | ∀ (n : ℕ) (j : Fin k) (q : Fin (n + 1)), shellWord (x j) n q ∈ I n j}

/-- The rank of a member of a finite alphabet is its number of predecessors. -/
def alphabetRank (I : Finset ℕ) (a : ℕ) : ℕ := (I.filter fun b => b < a).card

def paddedLetter (I : Finset ℕ) (padding a : ℕ) : Prop :=
  a ∈ I ∧ padding ≤ alphabetRank I a ∧ alphabetRank I a + padding < I.card

def inverseSigns (s : List Bool) : List Bool := s.reverse.map (! ·)

def slideSignsFrom (p : ℕ) : ℕ → List Bool
  | 0 => [true]
  | n + 1 =>
    let s := slideSignsFrom p n
    (List.replicate (p + n + 3) s).flatten ++
      (List.replicate (p + n + 2) (inverseSigns s)).flatten

def slideSigns (p n : ℕ) : List Bool := slideSignsFrom p (n - p)

def slidePeak (n : ℕ) : ℕ := 1 + ∑ h : Fin n, (h.val + 2)

def slideLength (N : ℕ) : ℕ := (slideSigns 0 N).length

def cropBound (N : ℕ) : ℕ := 2 * N * slideLength N

def enoughRanksForClosedWalks (b : ℕ → ℕ) : Prop :=
  ∀ n, slidePeak (n + 1) + (n + 1) + 2 ≤ 2 * b n + 1

def paddedSlide {k : ℕ} (I : SlideAlphabets k) (N : ℕ) (j : Fin k)
    (x y : TesterSpace k) : Prop :=
  x ∈ slideBox I ∧ y ∈ slideBox I ∧ positiveSlide N j x y ∧
  ∀ n ≥ N, ∀ q : Fin (n + 1),
    paddedLetter (I n j) (slideLength N) (shellWord (x j) n q) ∧
    paddedLetter (I n j) (slideLength N) (shellWord (y j) n q)

/-- Shared regularity, head, coordinate bounds, and witnesses in the
stabilization lemma. -/
def SlideStabilization {k D : ℕ} {A : Type*}
    (f : TesterSpace k → Quadrant D → A) (code : A → Cantor) (b Q : ℕ → ℕ)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ)
    (a a' : Fin k → Quadrant D) : Prop :=
  orderedSlideAlphabets I b ∧ head ∈ slideBox I ∧ 1 ≤ N ∧
  (∀ (v : Quadrant D) (p : ℕ), ContinuousOn (fun x => code (f x v) p) (slideBox I)) ∧
  (Finite A → ∀ (l : ℕ) (x y : TesterSpace k), x ∈ slideBox I → y ∈ slideBox I →
    agreeBefore l x y → ∀ v : Quadrant D, (∀ i, v i ≤ Q l) → f x v = f y v) ∧
  (∀ j i, a j i ≤ cropBound N ∧ a' j i ≤ cropBound N) ∧
  ∀ (j : Fin k) (x y : TesterSpace k), agreeBefore N x head → paddedSlide I N j x y →
    forward (a j) (f x) = forward (a' j) (f y)

abbrev SlideMatrix (D k : ℕ) := Fin D → Fin k → ℤ
abbrev IntSite (D : ℕ) := Fin D → ℤ

def slideMatInt {D k : ℕ} (T : SlideMatrix D k) (c : IntSite k) : IntSite D :=
  fun i => ∑ j, T i j * c j

def slideMatReal {D k : ℕ} (T : SlideMatrix D k) (c : Fin k → ℝ) : Fin D → ℝ :=
  fun i => ∑ j, (T i j : ℝ) * c j

def badSlideMatrix {D k : ℕ} (T : SlideMatrix D k) : Prop :=
  ¬ Function.Injective (slideMatReal T) ∨
  ∃ v ∈ Set.range (slideMatReal T), v ≠ 0 ∧ ∀ i, 0 ≤ v i

def slideMatrix {D k : ℕ} (a a' : Fin k → Quadrant D) : SlideMatrix D k :=
  fun i j => (a' j i : ℤ) - (a j i : ℤ)

def coefficientNorm {k : ℕ} (c : IntSite k) : ℕ := ∑ j, (c j).natAbs

def slideBounds (b K : ℕ → ℕ) : Prop :=
  Monotone K ∧ K 0 = 1 ∧
  (∀ n, 1 ≤ n → 1 ≤ K n ∧ cropBound n ≤ K n) ∧
  ∀ n, 20 * (slidePeak (n + 1) + (n + 1) + 2) * (K n + 1) +
    10 * (slideLength n + 1) ≤ b n

def coefficientWithin {D k : ℕ} (T : SlideMatrix D k) (N bound : ℕ)
    (c : IntSite k) : Prop :=
  coefficientNorm c ≤ bound ∧ (∀ i, (slideMatInt T c i).natAbs ≤ bound) ∧
  cropBound N * coefficientNorm c ≤ bound

/-- A size choice includes nonnegative coefficients for every possible
stabilized list of columns for which the geometry lemma supplies them. -/
def nonnegativeChoicesFit (D k : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ n ≥ 1, ∀ T : SlideMatrix D k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
    badSlideMatrix T → ∃ c : IntSite k, c ≠ 0 ∧ (∀ i, 0 ≤ slideMatInt T c i) ∧
      coefficientWithin T n (K n) c

/-- The two designated starting pairs, with either a shifted window or one
changed middle letter in the marked component of each tail shell. -/
def corridorPair {k : ℕ} (I : SlideAlphabets k) (head : TesterSpace k)
    (b : ℕ → ℕ) (N : ℕ) (j₀ : Fin k) (useSlide : Bool) (x y : TesterSpace k) : Prop :=
  x ∈ slideBox I ∧ y ∈ slideBox I ∧ agreeBefore N x head ∧ agreeBefore N y head ∧
  ∀ n ≥ N, ∀ (j : Fin k) (q : Fin (n + 1)),
    alphabetRank (I n j) (shellWord (x j) n q) = b n + 4 * q.val ∧
    alphabetRank (I n j) (shellWord (y j) n q) =
      if j = j₀ then
        if useSlide then b n + 4 * (q.val + 1)
        else b n + 4 * q.val + if q.val = n / 2 then 1 else 0
      else b n + 4 * q.val

abbrev SignedSlide (k : ℕ) := Fin k × Bool

def coefficientSteps {k : ℕ} (c : IntSite k) : List (SignedSlide k) :=
  (List.ofFn fun j : Fin k => List.replicate (c j).natAbs (j, decide (0 < c j))).flatten

def inverseSlides {k : ℕ} (s : List (SignedSlide k)) : List (SignedSlide k) :=
  s.reverse.map fun v => (v.1, !v.2)

def corridorSchedule {k : ℕ} (N l : ℕ) (c : IntSite k) : List (SignedSlide k) :=
  (slideSigns N l).flatMap fun sign =>
    if sign then coefficientSteps c else inverseSlides (coefficientSteps c)

def signedSum (s : List Bool) : ℤ := (s.map fun sign => if sign then 1 else -1).sum

def afterSlides {D k : ℕ} (T : SlideMatrix D k) (s : List (SignedSlide k))
    (v : IntSite D) (m : ℕ) : IntSite D :=
  fun i => v i + ((s.take m).map fun step => if step.2 then T i step.1 else -T i step.1).sum

def followsSlides {k : ℕ} (I : SlideAlphabets k) (N : ℕ)
    (s : List (SignedSlide k)) (p : ℕ → TesterSpace k) : Prop :=
  (∀ i ≤ s.length, p i ∈ slideBox I) ∧
  ∀ (i : ℕ) (hi : i < s.length),
    let step := s[i]
    if step.2 then paddedSlide I N step.1 (p i) (p (i + 1))
    else paddedSlide I N step.1 (p (i + 1)) (p i)

end HypersmoothCounterexamples.Comparisons


