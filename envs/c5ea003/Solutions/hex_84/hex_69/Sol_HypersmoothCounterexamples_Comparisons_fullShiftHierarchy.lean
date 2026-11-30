-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.fullShiftHierarchy
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T18:01:25.007386+00:00
-- url     : https://prove2.me/submissions/e72fd928-f6c4-411f-bbd2-07b98bfe7d46

import Definitions.hex_10.hex_77.Def_Hypersmooth20261125
import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
import Definitions.hex_ab.hex_0d.Def_QuadrantComparisons20261127
import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
import Definitions.hex_2c.hex_ea.Def_QuadrantShifts20261125
import Definitions.hex_50.hex_05.Def_QuadrantSlides20261127
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.NhdsWithin
import Theorems.hex_bd.hex_eb.Thm_HypersmoothCounterexamples_Comparisons_cantorProductToBinary
import Theorems.hex_12.hex_33.Thm_HypersmoothCounterexamples_Comparisons_finite_alphabet_separation

-- The retained declarations follow the original source order.
-- The two already-Proved inputs supply the finite alphabet separation and successor embedding.

-- BEGIN RETAINED MODULE HypersmoothProof.PlanarGeometry
section


set_option autoImplicit false

namespace HypersmoothCounterexamples



































end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.PlanarGeometry

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTester
section





set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons



theorem slideGrade_add {k : ℕ} (a b : Quadrant (k + 1)) :
    slideGrade (a + b) = slideGrade a + slideGrade b := by
  simp [slideGrade, Finset.sum_add_distrib]

theorem le_slideGrade {k : ℕ} (a : Quadrant (k + 1)) (i : Fin (k + 1)) :
    a i ≤ slideGrade a :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def slideCoordinate {k : ℕ} (j : Fin k) (a : Quadrant (k + 1)) : ℕ × ℕ :=
  (slideGrade a - a j.succ, a j.succ)

theorem slideCoordinate_add {k : ℕ} (j : Fin k) (a b : Quadrant (k + 1)) :
    slideCoordinate j (a + b) = slideCoordinate j a + slideCoordinate j b := by
  apply Prod.ext
  · change slideGrade (a + b) - (a j.succ + b j.succ) =
      (slideGrade a - a j.succ) + (slideGrade b - b j.succ)
    rw [slideGrade_add]
    have ha := le_slideGrade a j.succ
    have hb := le_slideGrade b j.succ
    omega
  · rfl

theorem slideCoordinate_surjective {k : ℕ} (j : Fin k) :
    Function.Surjective (slideCoordinate j) := by
  classical
  rintro ⟨i, q⟩
  let a : Quadrant (k + 1) := Fin.cons i (Pi.single j q)
  have hgrade : slideGrade a = i + q := by
    simp [a, slideGrade, Fin.sum_univ_succ]
  refine ⟨a, Prod.ext ?_ ?_⟩
  · simp [slideCoordinate, hgrade, a]
  · simp [slideCoordinate, a]

def slideName {k : ℕ} (x : TesterSpace k) (a : Quadrant (k + 1)) : ℕ × (Fin k → ℕ) :=
  (slideGrade a, fun j => planarLabel (x j) (slideCoordinate j a))

theorem slideName_observation_injective {k : ℕ} :
    Function.Injective (fun (x : TesterSpace k) (v : Quadrant (k + 1)) =>
      (slideName x v).2) := by
  intro x y h
  funext j
  apply planarLabel_injective
  funext p
  obtain ⟨v, rfl⟩ := slideCoordinate_surjective j p
  exact congrFun (congrFun h v) j

theorem slideName_observation_add {k : ℕ} (x : TesterSpace k) (a v : Quadrant (k + 1)) :
    (slideName x (v + a)).2 = (slideName (testerShift a x) v).2 := by
  funext j
  change planarLabel (x j) (slideCoordinate j (v + a)) =
    planarLabel (increasingShift (slideCoordinate j a) (x j)) (slideCoordinate j v)
  rw [planarLabel_increasingShift, slideCoordinate_add]

noncomputable def testerEncoding {k : ℕ} (x : TesterSpace k) (a : Quadrant (k + 1)) : ℕ :=
  Encodable.encode (slideName x a)

theorem continuous_testerEncoding {k : ℕ} :
    Continuous (testerEncoding (k := k)) := by
  apply continuous_pi
  intro a
  change Continuous (fun x : TesterSpace k => Encodable.encode (slideName x a))
  apply continuous_of_discreteTopology.comp
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro j
  exact ((continuous_apply (siteIndex (slideCoordinate j a))).comp continuous_subtype_val).comp
    (continuous_apply j)



theorem shellWord_eq_at {x : Increasing} (a b : ℕ) :
    shellWord x (a + b) ⟨b, by omega⟩ = planarLabel x (a, b) := by
  simp [shellWord]

theorem shellWord_strictMono (x : Increasing) (n : ℕ) : StrictMono (shellWord x n) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply x.property
  apply siteIndex_lt_iff.mpr
  right
  exact ⟨by change n - i.val + i.val = n - j.val + j.val; omega, h⟩

theorem positiveSlide_testerRel {k N : ℕ} {j : Fin k} {x y : TesterSpace k}
    (h : positiveSlide N j x y) : TesterRel k x y := by
  classical
  let a : Quadrant (k + 1) := Fin.cons N (Pi.single j 1)
  let b : Quadrant (k + 1) := Fin.cons (N + 1) (fun _ => 0)
  have hga : slideGrade a = N + 1 := by simp [slideGrade, a, Fin.sum_univ_succ]
  have hgb : slideGrade b = N + 1 := by simp [slideGrade, b, Fin.sum_univ_succ]
  refine ⟨a, b, hga.trans hgb.symm, ?_⟩
  funext i
  apply planarLabel_injective
  funext p
  change planarLabel (increasingShift (slideCoordinate i a) (x i)) p =
    planarLabel (increasingShift (slideCoordinate i b) (y i)) p
  rw [planarLabel_increasingShift, planarLabel_increasingShift]
  have hcb : slideCoordinate i b = (N + 1, 0) := by simp [slideCoordinate, b, hgb]
  by_cases hi : i = j
  · subst i
    have hca : slideCoordinate j a = (N, 1) := by simp [slideCoordinate, a, hga]
    rw [hca, hcb]
    obtain ⟨s, t⟩ := p
    let n := s + t + (N + 1)
    have hq : t < n := by dsimp [n]; omega
    have hn : N ≤ n := by dsimp [n]; omega
    have hh := h.2.2 n hn (⟨t, hq⟩ : Fin n)
    change planarLabel (x j) (s + N, t + 1) = planarLabel (y j) (s + (N + 1), t)
    unfold shellWord at hh
    change planarLabel (x j) (n - (t + 1), t + 1) =
      planarLabel (y j) (n - t, t) at hh
    rw [show n - (t + 1) = s + N by dsimp [n]; omega,
      show n - t = s + (N + 1) by dsimp [n]; omega] at hh
    exact hh
  · have hca : slideCoordinate i a = (N + 1, 0) := by
      simp [slideCoordinate, a, hga, Pi.single_eq_of_ne hi]
    rw [hca, hcb, h.2.1 i hi]

theorem measurable_testerEncoding {k : ℕ} :
    Measurable (testerEncoding (k := k)) := by
  apply measurable_pi_lambda
  intro a
  change Measurable (fun x : TesterSpace k => Encodable.encode (slideName x a))
  apply (measurable_of_countable (Encodable.encode : (ℕ × (Fin k → ℕ)) → ℕ)).comp
  apply Measurable.prodMk measurable_const
  apply measurable_pi_lambda
  intro j
  exact ((measurable_pi_apply (siteIndex (slideCoordinate j a))).comp measurable_subtype_coe).comp
    (measurable_pi_apply j)





end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesTester

-- BEGIN RETAINED MODULE HypersmoothProof.RamseyBasics
section





set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

/-- The infinite extensions of a finite stem, with all remaining entries in a reservoir. -/
def ramseyNeighborhood (a : Finset ℕ) (L : Set ℕ) : Set Increasing :=
  {x | (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L}

def Above (a : Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ i ∈ a, ∀ j ∈ L, i < j

theorem Above.mono {a : Finset ℕ} {L M : Set ℕ} (ha : Above a L) (h : M ⊆ L) :
    Above a M :=
  fun i hi j hj => ha i hi j (h hj)

theorem ramseyNeighborhood_mono (a : Finset ℕ) {L M : Set ℕ} (h : M ⊆ L) :
    ramseyNeighborhood a M ⊆ ramseyNeighborhood a L :=
  fun _ hx => ⟨hx.1, hx.2.trans (union_subset_union_right _ h)⟩

noncomputable def enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) : Increasing :=
  ⟨Nat.nth (· ∈ L), Nat.nth_strictMono hL⟩

@[simp] theorem range_enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) :
    range (enumerateIncreasing L hL).val = L := Nat.range_nth_of_infinite hL

theorem infinite_range_increasing (x : Increasing) : (range x.val).Infinite :=
  infinite_range_of_injective x.property.injective



theorem tail_infinite {L : Set ℕ} (hL : L.Infinite) (n : ℕ) :
    (L ∩ Ioi n).Infinite := by
  have h := hL.diff (finite_Iic (a := n))
  convert h using 1
  ext k
  simp [not_le]



structure RamseyStage (L : Set ℕ) where
  stem : Finset ℕ
  pool : Set ℕ
  subset_base : pool ⊆ L
  infinite_pool : pool.Infinite
  stem_below : Above stem pool













end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.RamseyBasics

-- BEGIN RETAINED MODULE HypersmoothProof.GalvinPrikry
section


set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

















theorem increasing_index_le (x : Increasing) (k : ℕ) : k ≤ x.val k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : x.val k < x.val (k + 1) := x.property (Nat.lt_succ_self k)
    change k + 1 ≤ x.val (k + 1)
    omega

theorem range_below_of_prefix {x y : Increasing} {B i : ℕ}
    (h : ∀ k < B, y.val k = x.val k) (hi : i < B) :
    i ∈ range y.val ↔ i ∈ range x.val := by
  constructor
  · rintro ⟨k, hk⟩
    have hkle := increasing_index_le y k
    rw [hk] at hkle
    exact ⟨k, (h k (hkle.trans_lt hi)).symm.trans hk⟩
  · rintro ⟨k, hk⟩
    have hkle := increasing_index_le x k
    rw [hk] at hkle
    exact ⟨k, (h k (hkle.trans_lt hi)).trans hk⟩











def RamseyCone (L : Set ℕ) : Set Increasing := {x | range x.val ⊆ L}













end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.GalvinPrikry

-- BEGIN RETAINED MODULE HypersmoothProof.Overlap
section









set_option autoImplicit false

namespace HypersmoothCounterexamples

abbrev IncreasingWord (I : Finset ℕ) (r : ℕ) :=
  {u : Fin r → ℕ // StrictMono u ∧ ∀ i, u i ∈ I}

def Overlap {I : Finset ℕ} {r : ℕ} (u v : IncreasingWord I r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

namespace OverlapProof

def oriented {V : Type*} (R : V → V → Prop) (b : Bool) (x y : V) : Prop :=
  if b then R x y else R y x

inductive Walk {V : Type*} (R : V → V → Prop) : List Bool → V → V → Prop
  | nil (x : V) : Walk R [] x x
  | cons {b : Bool} {s : List Bool} {x y z : V} :
      oriented R b x y → Walk R s y z → Walk R (b :: s) x z

variable {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}

theorem Walk.append {s t : List Bool} {x y z : V} (h : Walk R s x y)
    (k : Walk R t y z) : Walk R (s ++ t) x z := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

def inverse (s : List Bool) : List Bool := s.reverse.map (! ·)

theorem Walk.reverse {s : List Bool} {x y : V} (h : Walk R s x y) :
    Walk R (inverse s) y x := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    simp only [inverse, List.reverse_cons, List.map_append, List.map_singleton]
    apply ih.append
    exact .cons (by cases b <;> simpa [oriented] using he) (.nil x)

theorem Walk.map {s : List Bool} {x y : V} (h : Walk R s x y) (f : V → W)
    (hf : ∀ a b, R a b → S (f a) (f b)) : Walk S s (f x) (f y) := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    apply Walk.cons _ ih
    cases b <;> exact hf _ _ he



theorem Walk.eq_of_nil {x y : V} (h : Walk R [] x y) : x = y := by
  cases h
  rfl

theorem Walk.exists_middle {b : Bool} {s : List Bool} {x y : V}
    (h : Walk R (b :: s) x y) : ∃ z, oriented R b x z ∧ Walk R s z y := by
  cases h with
  | cons he hw => exact ⟨_,he,hw⟩

def copies (s : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => s ++ copies s n

theorem Walk.repeat {s : List Bool} {x : V} (h : Walk R s x x) (n : ℕ) :
    Walk R (copies s n) x x := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact h.append ih

def step (b : Bool) : ℤ := if b then 1 else -1
def total (s : List Bool) : ℤ := (s.map step).sum

theorem total_append (s t : List Bool) : total (s ++ t) = total s + total t := by
  simp [total, List.sum_append]

theorem total_inverse (s : List Bool) : total (inverse s) = -total s := by
  induction s with
  | nil => simp [total, inverse]
  | cons b s ih =>
    have he : inverse (b :: s) = inverse s ++ [!b] := by simp [inverse]
    rw [he, total_append, ih]
    cases b <;> simp [total,step]

theorem total_copies (s : List Bool) (n : ℕ) : total (copies s n) = n * total s := by
  induction n with
  | zero => simp [copies,total]
  | succ n ih => simp [copies,total_append,ih,Int.natCast_succ,Int.add_mul,Int.add_comm]



def extendSigns (s : List Bool) (r : ℕ) : List Bool :=
  copies s (r+1) ++ copies (inverse s) r

theorem total_extendSigns (s : List Bool) (r : ℕ) (hs : total s = 1) :
    total (extendSigns s r) = 1 := by
  simp [extendSigns,total_append,total_copies,total_inverse,hs]





theorem Walk.extend {s : List Bool} {x : V} (h : Walk R s x x) (r : ℕ) :
    Walk R (extendSigns s r) x x :=
  (h.repeat (r+1)).append (h.reverse.repeat r)













def shiftedLetters (r : ℕ) (z : ℤ) : ℤ := if z < (r : ℤ)+1 then z-1 else z

theorem strictMono_shiftedLetters (r : ℕ) : StrictMono (shiftedLetters r) := by
  intro x y hxy
  unfold shiftedLetters
  split <;> split <;> omega









theorem Walk.pi {J : Type*} {X : J → Type*} {R : ∀ j, X j → X j → Prop}
    {s : List Bool} {x y : ∀ j, X j} (h : ∀ j, Walk (R j) s (x j) (y j)) :
    Walk (fun a b => ∀ j, R j (a j) (b j)) s x y := by
  classical
  induction s generalizing x y with
  | nil =>
    have hxy : x = y := funext (fun j => (h j).eq_of_nil)
    subst y
    exact .nil _
  | cons b s ih =>
    have h' (j : J) : ∃ z : X j, oriented (R j) b (x j) z ∧ Walk (R j) s z (y j) :=
      (h j).exists_middle
    choose z he hw using h'
    apply Walk.cons ?_ (ih hw)
    cases b <;> exact he





end OverlapProof



end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.Overlap

-- BEGIN RETAINED MODULE HypersmoothProof.PlanarBlocks
section





set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

theorem siteIndex_lt_diagonalStart_iff (v : ℕ × ℕ) (n : ℕ) :
    siteIndex v < diagonalStart n ↔ v.1 + v.2 < n := by
  rw [← show siteIndex (n,0) = diagonalStart n by simp [siteIndex], siteIndex_lt_iff]
  simp

theorem siteIndex_siteEquiv_symm (k : ℕ) : siteIndex (siteEquiv.symm k) = k :=
  siteEquiv.apply_symm_apply k















section BlockProduct

variable (n : ℕ) (I : ℕ → Finset ℕ)

/-- The increasing word of the jth shell after the stem. -/
abbrev BlockWord (j : ℕ) := IncreasingWord (I j) (n+j+1)

abbrev BlockProduct := ∀ j : ℕ, BlockWord n I j

instance (j : ℕ) : Finite (BlockWord n I j) := by
  let f (u : BlockWord n I j) (k : Fin (n+j+1)) : ↥(I j) :=
    ⟨u.val k, u.property.2 k⟩
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  funext k
  exact congrArg Subtype.val (congrFun huv k)

noncomputable def blockSite (k : ℕ) : ℕ × ℕ :=
  siteEquiv.symm (diagonalStart n + k)

theorem blockSite_sum_ge (k : ℕ) : n ≤ (blockSite n k).1 + (blockSite n k).2 := by
  by_contra! h
  have hh := (siteIndex_lt_diagonalStart_iff (blockSite n k) n).mpr h
  rw [blockSite, siteIndex_siteEquiv_symm] at hh
  omega

noncomputable def blockNumber (k : ℕ) : ℕ :=
  (blockSite n k).1 + (blockSite n k).2 - n

noncomputable def blockColumn (k : ℕ) : Fin (n + blockNumber n k + 1) :=
  ⟨(blockSite n k).2, by
    have h := blockSite_sum_ge n k
    unfold blockNumber
    omega⟩

noncomputable def blocksVal (w : BlockProduct n I) (k : ℕ) : ℕ :=
  (w (blockNumber n k)).val (blockColumn n k)

theorem blocksVal_mem (w : BlockProduct n I) (k : ℕ) :
    blocksVal n I w k ∈ I (blockNumber n k) :=
  (w (blockNumber n k)).property.2 _



theorem block_eval_eq (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val = b.val) :
    (w j).val a = (w k).val b := by
  subst k
  exact congrArg _ (Fin.ext hab)

theorem block_eval_lt (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val < b.val) :
    (w j).val a < (w k).val b := by
  subst k
  exact (w j).property.1 hab

theorem blocksVal_on_shell (w : BlockProduct n I) (j i : ℕ) (hi : i < n+j+1) :
    blocksVal n I w (diagonalStart (n+j) + i - diagonalStart n) = (w j).val ⟨i, hi⟩ := by
  let v : ℕ×ℕ := (n+j-i,i)
  have hv0 : v.1 + v.2 = n+j := by dsimp [v]; omega
  have hstart : diagonalStart n ≤ diagonalStart (n+j) + i :=
    le_trans (diagonalStart_strictMono.monotone (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hv : siteIndex v = diagonalStart (n+j)+i := by unfold siteIndex; rw [hv0]
  let k := diagonalStart (n+j) + i - diagonalStart n
  have hs : blockSite n k = v := by
    apply siteIndex_injective
    rw [blockSite, siteIndex_siteEquiv_symm, hv]
    dsimp [k]
    omega
  have hj : blockNumber n k = j := by unfold blockNumber; rw [hs, hv0]; omega
  change (w (blockNumber n k)).val (blockColumn n k) = (w j).val ⟨i, hi⟩
  exact block_eval_eq n I w hj (congrArg Prod.snd hs)

theorem blocksVal_strictMono
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    StrictMono (blocksVal n I w) := by
  intro k l hkl
  have hsite : siteIndex (blockSite n k) < siteIndex (blockSite n l) := by
    simp only [blockSite, siteIndex_siteEquiv_symm]
    omega
  rcases siteIndex_lt_iff.mp hsite with hs | ⟨hs, hcol⟩
  · have h1 := blockSite_sum_ge n k
    have h2 := blockSite_sum_ge n l
    have hl : blockNumber n k < blockNumber n l := by unfold blockNumber; omega
    exact hI _ _ hl _ (blocksVal_mem _ _ _ _) _ (blocksVal_mem _ _ _ _)
  · have he : blockNumber n k = blockNumber n l := by unfold blockNumber; rw [hs]
    exact block_eval_lt n I w he hcol

noncomputable def blockTail
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    Increasing := ⟨blocksVal n I w, blocksVal_strictMono n I hI w⟩



end BlockProduct

end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.PlanarBlocks

-- BEGIN RETAINED MODULE ComparisonProof.SlidesBoxes
section




set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem shellWords_injective (x y : Increasing)
    (h : ∀ n, shellWord x n = shellWord y n) : x = y := by
  apply planarLabel_injective
  funext p
  obtain ⟨i,j⟩ := p
  rw [← shellWord_eq_at (x := x) i j, ← shellWord_eq_at (x := y) i j, h]

abbrev SlideBoxProduct {k : ℕ} (I : SlideAlphabets k) :=
  ∀ (n : ℕ) (j : Fin k), BlockWord 0 (fun m => I m j) n

theorem shellOrder {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (j : Fin k) :
    ∀ n m, n < m → ∀ x ∈ I n j, ∀ y ∈ I m j, x < y :=
  fun n m h => hI.2 n m j j (Or.inl h)

noncomputable def slideBoxDecode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) : TesterSpace k :=
  fun j => blockTail 0 (fun n => I n j) (shellOrder hI j) (fun n => words n j)

theorem slideBoxDecode_shell {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) (n : ℕ)
    (j : Fin k) (q : Fin (n+1)) :
    shellWord (slideBoxDecode hI words j) n q =
      (words n j).val ⟨q.val, by simpa only [Nat.zero_add] using q.isLt⟩ := by
  have hsite : siteIndex (n - q.val, q.val) = diagonalStart n + q.val := by
    unfold siteIndex
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ q.isLt)]
  change blocksVal 0 (fun m => I m j) (fun m => words m j) (siteIndex (n - q.val, q.val)) = _
  rw [hsite]
  simpa [diagonalStart] using
    (blocksVal_on_shell 0 (fun m => I m j) (fun m => words m j) n q.val
      (by simpa only [Nat.zero_add] using q.isLt))

theorem slideBoxDecode_mem {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) :
    slideBoxDecode hI words ∈ slideBox I := by
  intro n j q
  rw [slideBoxDecode_shell]
  exact (words n j).property.2 _

def slideBoxEncode {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (hx : x ∈ slideBox I) : SlideBoxProduct I :=
  fun n j => ⟨fun q => shellWord (x j) n ⟨q.val, by simpa only [Nat.zero_add] using q.isLt⟩,
    fun _ _ h => shellWord_strictMono (x j) n h, fun _ => hx n j _⟩











def rankLetter (I : Finset ℕ) (r : Fin I.card) : ℕ := I.orderEmbOfFin rfl r

theorem rankLetter_mem (I : Finset ℕ) (r : Fin I.card) : rankLetter I r ∈ I :=
  I.orderEmbOfFin_mem rfl r

theorem rankLetter_strictMono (I : Finset ℕ) : StrictMono (rankLetter I) :=
  (I.orderEmbOfFin rfl).strictMono

theorem rankLetter_surjOn (I : Finset ℕ) {a : ℕ} (ha : a ∈ I) :
    ∃ r, rankLetter I r = a := by
  obtain ⟨q,hq⟩ := (I.orderIsoOfFin rfl).surjective ⟨a,ha⟩
  exact ⟨q,congrArg Subtype.val hq⟩

theorem alphabetRank_rankLetter (I : Finset ℕ) (r : Fin I.card) :
    alphabetRank I (rankLetter I r) = r.val := by
  classical
  let f (q : Fin r.val) : ℕ := rankLetter I (Fin.castLE r.isLt.le q)
  have hf : Function.Injective f := fun _ _ h =>
    Fin.ext (congrArg (fun q : Fin I.card => q.val) ((rankLetter_strictMono I).injective h))
  have he : I.filter (fun a => a < rankLetter I r) = Finset.univ.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨q,rfl⟩ := rankLetter_surjOn I (Finset.mem_filter.mp ha).1
      have hq := (rankLetter_strictMono I).lt_iff_lt.mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨⟨q.val,hq⟩,Finset.mem_univ _,rfl⟩
    · intro ha
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨rankLetter_mem _ _, (rankLetter_strictMono I) q.isLt⟩
  rw [alphabetRank, he, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]



theorem alphabetRank_injectiveOn (I : Finset ℕ) : InjOn (alphabetRank I) (I : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I hx
  obtain ⟨s,rfl⟩ := rankLetter_surjOn I hy
  rw [alphabetRank_rankLetter,alphabetRank_rankLetter] at hxy
  exact congrArg (rankLetter I) (Fin.ext hxy)

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesBoxes

-- BEGIN RETAINED MODULE ComparisonProof.SlidesPacking
section



set_option autoImplicit false

open scoped BigOperators
open Set Topology

namespace HypersmoothCounterexamples.Comparisons

/-- The first coordinate of the next packed block. -/
def packedStart (width : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, width m

@[simp] theorem packedStart_zero (width : ℕ → ℕ) : packedStart width 0 = 0 := by
  simp [packedStart]

theorem packedStart_succ (width : ℕ → ℕ) (n : ℕ) :
    packedStart width (n+1) = packedStart width n + width n :=
  Finset.sum_range_succ _ _

theorem packedStart_strictMono {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) :
    StrictMono (packedStart width) :=
  strictMono_nat_of_lt_succ fun n => by rw [packedStart_succ]; have := hwidth n; omega

theorem index_le_packedStart {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) (n : ℕ) :
    n ≤ packedStart width n := by
  induction n with
  | zero => simp
  | succ n ih => rw [packedStart_succ]; have := hwidth n; omega

noncomputable def packedBlock (width : ℕ → ℕ) (hwidth : ∀ n, 0 < width n) (p : ℕ) : ℕ :=
  Nat.find (show ∃ n, p < packedStart width (n+1) from
    ⟨p,(Nat.lt_succ_self p).trans_le (index_le_packedStart hwidth _)⟩)

theorem lt_packedBlock_succ {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) (p : ℕ) :
    p < packedStart width (packedBlock width hwidth p + 1) := by
  unfold packedBlock
  exact Nat.find_spec (show ∃ n, p < packedStart width (n+1) from
    ⟨p,(Nat.lt_succ_self p).trans_le (index_le_packedStart hwidth _)⟩)

theorem packedBlock_le_of_lt {width : ℕ → ℕ} {p n : ℕ} (hwidth : ∀ n, 0 < width n)
    (h : p < packedStart width (n+1)) : packedBlock width hwidth p ≤ n :=
  Nat.find_min' _ h

theorem packedStart_packedBlock_le {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) (p : ℕ) :
    packedStart width (packedBlock width hwidth p) ≤ p := by
  by_contra! h
  generalize he : packedBlock width hwidth p = n at h
  cases n with
  | zero => simp at h
  | succ n =>
      have hh := packedBlock_le_of_lt hwidth h
      rw [he] at hh
      omega

theorem packedBlock_eq_of_between {width : ℕ → ℕ} {p n : ℕ} (hwidth : ∀ n, 0 < width n)
    (hlo : packedStart width n ≤ p) (hhi : p < packedStart width (n+1)) :
    packedBlock width hwidth p = n := by
  refine le_antisymm (packedBlock_le_of_lt hwidth hhi) ?_
  by_contra! hc
  have hh := (packedStart_strictMono hwidth).monotone (Nat.succ_le_of_lt hc)
  exact (lt_packedBlock_succ hwidth p).not_ge (hh.trans hlo)

theorem packedBlock_monotone {width : ℕ → ℕ} (hwidth : ∀ n, 0 < width n) :
    Monotone (packedBlock width hwidth) := by
  intro p q hpq
  exact packedBlock_le_of_lt hwidth (hpq.trans_lt (lt_packedBlock_succ hwidth q))

noncomputable def packedColumn (width : ℕ → ℕ) (hwidth : ∀ n, 0 < width n) (p : ℕ) :
    Fin (width (packedBlock width hwidth p)) :=
  ⟨p - packedStart width (packedBlock width hwidth p), by
    have hh := lt_packedBlock_succ hwidth p
    have hl := packedStart_packedBlock_le hwidth p
    rw [packedStart_succ] at hh
    omega⟩

noncomputable def packedValue (width : ℕ → ℕ) (hwidth : ∀ n, 0 < width n)
    (w : ∀ n, Fin (width n) → ℕ) (p : ℕ) : ℕ :=
  w (packedBlock width hwidth p) (packedColumn width hwidth p)

theorem packedValue_eval_eq {width : ℕ → ℕ} {hwidth : ∀ n, 0 < width n}
    (w : ∀ n, Fin (width n) → ℕ) (p n q : ℕ) {hq : q < width n}
    (h : packedBlock width hwidth p = n) (hcol : (packedColumn width hwidth p).val = q) :
    packedValue width hwidth w p = w n ⟨q,hq⟩ := by
  subst n
  exact congrArg (w _) (Fin.ext hcol)

theorem packedValue_at {width : ℕ → ℕ} {hwidth : ∀ n, 0 < width n}
    (w : ∀ n, Fin (width n) → ℕ) (n : ℕ) (q : Fin (width n)) :
    packedValue width hwidth w (packedStart width n + q.val) = w n q := by
  let p := packedStart width n + q.val
  have hblock : packedBlock width hwidth p = n :=
    packedBlock_eq_of_between hwidth (Nat.le_add_right _ _) (by
      dsimp [p]
      rw [packedStart_succ]
      exact Nat.add_lt_add_left q.isLt _)
  apply packedValue_eval_eq w p n q.val hblock
  change packedStart width n + q.val - packedStart width (packedBlock width hwidth p) = q.val
  rw [hblock]
  omega

theorem packedValue_strictMono {width : ℕ → ℕ} {hwidth : ∀ n, 0 < width n}
    (w : ∀ n, Fin (width n) → ℕ)
    (hw : ∀ n, StrictMono (w n))
    (horder : ∀ n m, n < m → ∀ i j, w n i < w m j) :
    StrictMono (packedValue width hwidth w) := by
  intro p q hpq
  let n := packedBlock width hwidth p
  let m := packedBlock width hwidth q
  have hnm : n ≤ m := packedBlock_monotone hwidth hpq.le
  rcases hnm.lt_or_eq with hlt | he
  · exact horder n m hlt _ _
  have hp : packedStart width n ≤ p := packedStart_packedBlock_le hwidth p
  have hq : packedStart width m ≤ q := packedStart_packedBlock_le hwidth q
  have hc : (packedColumn width hwidth p).val < (packedColumn width hwidth q).val := by
    change p - packedStart width n < q - packedStart width m
    rw [← he] at *
    omega
  let j : Fin (width n) := ⟨(packedColumn width hwidth q).val, he ▸
    (show (packedColumn width hwidth q).val < width m from (packedColumn width hwidth q).isLt)⟩
  have hj : packedValue width hwidth w q = w n j :=
    packedValue_eval_eq _ q n _ he.symm rfl
  rw [hj]
  exact hw n hc

noncomputable def packedIncreasing {width : ℕ → ℕ} {hwidth : ∀ n, 0 < width n}
    (w : ∀ n, Fin (width n) → ℕ)
    (hw : ∀ n, StrictMono (w n))
    (horder : ∀ n m, n < m → ∀ i j, w n i < w m j) : Increasing :=
  ⟨packedValue width hwidth w, packedValue_strictMono w hw horder⟩

theorem shellWidth_packedStart (n : ℕ) : packedStart (fun m => m+1) n = diagonalStart n := by
  induction n with
  | zero => simp [diagonalStart]
  | succ n ih => rw [packedStart_succ, diagonalStart_succ, ih]

theorem shellWord_packedIncreasing
    (w : ∀ n, Fin (n+1) → ℕ)
    (hw : ∀ n, StrictMono (w n))
    (horder : ∀ n m, n < m → ∀ i j, w n i < w m j)
    (n : ℕ) (q : Fin (n+1)) :
    shellWord (packedIncreasing (hwidth := fun n => Nat.succ_pos n) w hw horder) n q = w n q := by
  have hn : n - q.val + q.val = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp q.isLt)
  change packedValue _ _ w (diagonalStart (n-q.val+q.val) + q.val) = _
  rw [hn,← shellWidth_packedStart]
  exact packedValue_at w n q

/-- The order of a shell/component pair in a single packed stream. -/
def slideSlot {k : ℕ} (n : ℕ) (j : Fin k) : ℕ := k*n + j.val

theorem slideSlot_div {k : ℕ} (n : ℕ) (j : Fin k) : slideSlot n j / k = n := by
  unfold slideSlot
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,Nat.add_zero]

theorem slideSlot_mod {k : ℕ} (n : ℕ) (j : Fin k) : slideSlot n j % k = j.val := by
  unfold slideSlot
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem slideSlot_equiv {k : ℕ} (hk : 0 < k) (p : ℕ) :
    slideSlot (p/k) (⟨p%k,Nat.mod_lt _ hk⟩ : Fin k) = p :=
  Nat.div_add_mod p k

theorem slideSlot_lt_iff {k : ℕ} {n m : ℕ} {i j : Fin k} :
    slideSlot n i < slideSlot m j ↔ n < m ∨ (n = m ∧ i < j) := by
  change k*n+i.val < k*m+j.val ↔ n < m ∨ (n=m ∧ i.val<j.val)
  constructor
  · intro h
    rcases lt_trichotomy n m with hnm | hnm | hnm
    · exact Or.inl hnm
    · right
      subst m
      exact ⟨rfl, Nat.add_lt_add_iff_left.mp h⟩
    · have hle : k*(m+1) ≤ k*n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hnm)
      rw [Nat.mul_succ] at hle
      have hi := j.isLt
      omega
  · rintro (hnm | ⟨rfl,hnm⟩)
    · have hle : k*(n+1) ≤ k*m := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hnm)
      rw [Nat.mul_succ] at hle
      have hi := i.isLt
      omega
    · exact Nat.add_lt_add_left hnm _

def slideSlotWidth {k : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (p : ℕ) : ℕ :=
  p/k + 1 + if marked = some ⟨p%k,Nat.mod_lt _ hk⟩ then 1 else 0

theorem slideSlotWidth_pos {k : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (p : ℕ) :
    0 < slideSlotWidth hk marked p := by
  simp [slideSlotWidth]

theorem slideSlotWidth_at {k : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (n : ℕ) (j : Fin k) :
    slideSlotWidth hk marked (slideSlot n j) = n+1 + if marked = some j then 1 else 0 := by
  simp [slideSlotWidth,slideSlot_div,slideSlot_mod]

/-- Reading one component of a packed sequence, with either endpoint of the
extra overlap letter when that component is marked. -/
def readPackedWord {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) (n : ℕ) (j : Fin k) (q : Fin (n+1)) : ℕ :=
  u.val (packedStart (slideSlotWidth hk marked) (slideSlot n j) + q.val +
    if marked = some j ∧ second = true then 1 else 0)

theorem readPackedWord_rank_lt {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (n : ℕ) (j : Fin k) (q : Fin (n+1)) :
    q.val + (if marked = some j ∧ second = true then 1 else 0) <
      slideSlotWidth hk marked (slideSlot n j) := by
  have hq := q.isLt
  rw [slideSlotWidth_at]
  by_cases hj : marked = some j <;> cases second <;> simp [hj] <;> omega

theorem readPackedWord_strictMono {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) (n : ℕ) (j : Fin k) :
    StrictMono (readPackedWord hk marked second u n j) := by
  intro i t hit
  apply u.property
  exact Nat.add_lt_add_right (Nat.add_lt_add_left hit _) _

theorem readPackedWord_order {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) {n m : ℕ} {i j : Fin k}
    (h : n < m ∨ (n=m ∧ i<j)) (q : Fin (n+1)) (r : Fin (m+1)) :
    readPackedWord hk marked second u n i q < readPackedWord hk marked second u m j r := by
  apply u.property
  have hslot := slideSlot_lt_iff.mpr h
  have hle := (packedStart_strictMono (slideSlotWidth_pos hk marked)).monotone
    (Nat.succ_le_of_lt hslot)
  have hq := readPackedWord_rank_lt hk marked second n i q
  rw [packedStart_succ] at hle
  omega

noncomputable def readPackedTester {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) : TesterSpace k :=
  fun j => packedIncreasing (hwidth := fun n => Nat.succ_pos n)
    (fun n => readPackedWord hk marked second u n j)
    (fun n => readPackedWord_strictMono hk marked second u n j)
    (fun _ _ h => readPackedWord_order hk marked second u (Or.inl h))

theorem readPackedTester_shell {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) (u : Increasing) (n : ℕ) (j : Fin k) (q : Fin (n+1)) :
    shellWord (readPackedTester hk marked second u j) n q =
      readPackedWord hk marked second u n j q :=
  shellWord_packedIncreasing _ _ _ _ _



theorem measurable_readPackedTester {k : ℕ} (hk : 0 < k) (marked : Option (Fin k))
    (second : Bool) : Measurable (readPackedTester hk marked second) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro p
  simp only [packedValue,readPackedWord]
  exact (measurable_pi_apply _).comp measurable_subtype_coe

theorem readPackedTester_slide {k : ℕ} (hk : 0 < k) (j : Fin k) (u : Increasing) :
    positiveSlide 0 j (readPackedTester hk (some j) false u) (readPackedTester hk (some j) true u) := by
  refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim, ?_, ?_⟩
  · intro i hij
    apply shellWords_injective
    intro n
    funext q
    rw [readPackedTester_shell,readPackedTester_shell]
    simp [readPackedWord,Ne.symm hij]
  · intro n _ q
    rw [readPackedTester_shell,readPackedTester_shell]
    unfold readPackedWord
    simp only [and_self, Bool.false_eq_true, and_false, if_false,
      if_true, Fin.val_succ, Fin.val_castSucc, Nat.add_zero]
    rw [Nat.add_assoc]

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesPacking

-- BEGIN RETAINED MODULE ComparisonProof.FreshTable
section





set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private structure Prescription (K A : Type*) where
  used : Finset K
  value : K → A











end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.FreshTable

-- BEGIN RETAINED MODULE HypersmoothProof.Foundations
section


set_option autoImplicit false

namespace HypersmoothCounterexamples







theorem BorelReducible.trans {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {D : Y → Y → Prop} {F : Z → Z → Prop}
    (hED : BorelReducible E D) (hDF : BorelReducible D F) : BorelReducible E F := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨g, hg, hred'⟩ := hDF
  exact ⟨g ∘ f, hg.comp hf, fun x y => (hred x y).trans (hred' (f x) (f y))⟩

end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.Foundations

-- BEGIN RETAINED MODULE ComparisonProof.Core
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons



















theorem shiftRel_letterMap_iff {d : ℕ} {A B : Type*} {code : A → B}
    (hinj : Function.Injective code) (x y : Quadrant d → A) :
    ShiftRel d B (code ∘ x) (code ∘ y) ↔ ShiftRel d A x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => hinj (congrFun h v)⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => congrArg code (congrFun h v)⟩

theorem shiftRel_letterMap_reduces {d : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {code : A → B} (hinj : Function.Injective code) (hm : Measurable code) :
    BorelReducible (ShiftRel d A) (ShiftRel d B) :=
  ⟨fun x => code ∘ x, measurable_pi_lambda _ fun _ => hm.comp (measurable_pi_apply _),
    fun x y => (shiftRel_letterMap_iff hinj x y).symm⟩









theorem shiftRel_nat_to_cantor (d : ℕ) : BorelReducible (ShiftRel d ℕ) (ShiftRel d Cantor) := by
  let code (n : ℕ) : Cantor := fun k => decide (k = n)
  have hInj : Function.Injective code := by
    intro n m h
    have h' := congrFun h n
    simp [code] at h'
    exact h'
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)





end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.Core

-- BEGIN RETAINED MODULE ComparisonProof.TwoTracks
section





set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons



private structure WordRequest where
  a : ℕ
  b : ℕ
  step : ℕ
  different : a ≠ b
  positive : 0 < step

private instance : Countable WordRequest := by
  let f (q : WordRequest) := (q.a, q.b, q.step)
  apply Function.Injective.countable (f := f)
  intro x y h
  cases x
  cases y
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  subst_vars
  rfl

















def bitSchedule (t : ℕ) : ℕ := (Nat.unpair t).1

theorem bitSchedule_unbounded (j bound : ℕ) : ∃ t ≥ bound, bitSchedule t = j := by
  refine ⟨Nat.pair j bound, ?_, ?_⟩
  · simpa using Nat.unpair_right_le (Nat.pair j bound)
  · simp [bitSchedule, Nat.unpair_pair]















end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.TwoTracks

-- BEGIN RETAINED MODULE ComparisonProof.ParametricTagBoxes
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A product of copies of Cantor space with an independent embedding in each coordinate. -/
structure TagRectangle where
  embed : ℕ → Cantor → Cantor
  embedding : ∀ m, Topology.IsEmbedding (embed m)

def TagRectangle.carrier (P : TagRectangle) : Set (ℕ → Cantor) :=
  {x | ∀ m, x m ∈ Set.range (P.embed m)}

theorem TagRectangle.ext_embed {P Q : TagRectangle} (h : P.embed = Q.embed) : P = Q := by
  cases P with
  | mk f hf =>
    cases Q with
    | mk g hg =>
      dsimp only at h
      subst g
      rfl

def TagRectangle.initial : TagRectangle where
  embed _ := id
  embedding _ := Topology.IsEmbedding.id



theorem TagRectangle.compactCoordinate (P : TagRectangle) (m : ℕ) :
    IsCompact (Set.range (P.embed m)) := isCompact_range (P.embedding m).continuous

def tagPrefix (a : Cantor) (n : ℕ) (x : Cantor) (i : ℕ) : Bool :=
  if i < n then a i else x (i - n)

theorem tagPrefix_continuous (a : Cantor) (n : ℕ) : Continuous (tagPrefix a n) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simpa [tagPrefix, h] using (continuous_const : Continuous (fun _ : Cantor => a i))
  · simpa [tagPrefix, h] using (continuous_apply (i - n) : Continuous (fun x : Cantor => x (i - n)))

theorem tagPrefix_injective (a : Cantor) (n : ℕ) : Function.Injective (tagPrefix a n) := by
  intro x y he
  funext i
  have h := congrFun he (n + i)
  simpa [tagPrefix] using h

theorem tagPrefix_embedding (a : Cantor) (n : ℕ) : Topology.IsEmbedding (tagPrefix a n) :=
  (Continuous.isClosedEmbedding (tagPrefix_continuous a n) (tagPrefix_injective a n)).isEmbedding

theorem tagPrefix_agrees (a x : Cantor) (n i : ℕ) (hi : i < n) : tagPrefix a n x i = a i :=
  if_pos hi

theorem continuous_cantor_finite_reading {g : Cantor → Cantor} (hg : Continuous g)
    (a : Cantor) (n : ℕ) : ∃ N, ∀ x : Cantor, (∀ j < N, x j = a j) → ∀ i < n, g x i = g a i := by
  have one (i : ℕ) : ∃ N, ∀ x : Cantor, (∀ j < N, x j = a j) → g x i = g a i := by
    let U := {x | g x i = g a i}
    have op : IsOpen U := (isOpen_discrete ({g a i} : Set Bool)).preimage ((continuous_apply i).comp hg)
    have mem : a ∈ U := rfl
    obtain ⟨s, _, hs, hsub⟩ := (isOpen_pi_iff.mp op) a mem
    refine ⟨s.sup (fun j => j + 1), fun x hx => hsub ?_⟩
    intro j hj
    rw [hx j ((Nat.lt_succ_self j).trans_le (Finset.le_sup hj))]
    exact (hs j hj).2
  choose N hN using one
  refine ⟨(Finset.range n).sup N, fun x hx i hi => hN i x fun j hj => ?_⟩
  exact hx j (hj.trans_le (Finset.le_sup (Finset.mem_range.mpr hi)))

/-- Split an embedded Cantor set into two smaller embedded sets, each in a
cylinder of the requested depth, and separate the two by one output bit. -/
theorem splitCantorEmbedding {g : Cantor → Cantor} (hg : Topology.IsEmbedding g) (n : ℕ) :
    ∃ (child : Bool → Cantor → Cantor),
      (∀ b, Topology.IsEmbedding (child b)) ∧
      (∀ b, Set.range (child b) ⊆ Set.range g) ∧
      Disjoint (Set.range (child false)) (Set.range (child true)) ∧
      ∀ b x y i, i < n → child b x i = child b y i := by
  let a (b : Bool) : Cantor := fun _ => b
  have dne : g (a false) ≠ g (a true) := by
    intro e
    exact Bool.false_ne_true (congrFun (hg.injective e) 0)
  obtain ⟨j, hj⟩ : ∃ j, g (a false) j ≠ g (a true) j := by
    by_contra! h
    exact dne (funext h)
  choose N hN using fun b => continuous_cantor_finite_reading hg.continuous (a b) (max n (j + 1))
  let child (b : Bool) := g ∘ tagPrefix (a b) (N b)
  have fixed (b : Bool) (x : Cantor) : ∀ i < max n (j + 1), child b x i = g (a b) i :=
    hN b _ (fun i hi => tagPrefix_agrees _ _ _ _ hi)
  refine ⟨child, fun b => hg.comp (tagPrefix_embedding _ _), ?_, ?_, ?_⟩
  · rintro b _ ⟨x, rfl⟩
    exact Set.mem_range_self _
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    exact hj ((fixed false x j ((Nat.lt_succ_self _).trans_le (le_max_right _ _))).symm.trans
      ((congrFun he j).symm.trans (fixed true y j ((Nat.lt_succ_self _).trans_le (le_max_right _ _)))))
  · intro b x y i hi
    exact (fixed b x i (hi.trans_le (le_max_left _ _))).trans (fixed b y i (hi.trans_le (le_max_left _ _))).symm

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricTagBoxes

-- BEGIN RETAINED MODULE ComparisonProof.RamseyWordProjection
section



set_option autoImplicit false
open Set Filter Topology

namespace HypersmoothCounterexamples.Comparisons

abbrev FiniteCantorLetter := {x : Cantor // ∃ n : ℕ, ∀ i > n, x i = false}

instance : Inhabited FiniteCantorLetter := ⟨⟨fun _ => false, ⟨0, fun _ _ => rfl⟩⟩⟩

noncomputable def finiteCantorAlphabet (n : ℕ) : Finset FiniteCantorLetter := by
  classical
  exact Finset.univ.image (fun x : Fin (n + 1) → Bool =>
    ⟨fun i => if h : i < n + 1 then x ⟨i, h⟩ else false,
      ⟨n, fun i hi => dif_neg (by omega)⟩⟩)

theorem mem_finiteCantorAlphabet {x : FiniteCantorLetter} {n : ℕ} :
    x ∈ finiteCantorAlphabet n ↔ ∀ i > n, x.val i = false := by
  classical
  unfold finiteCantorAlphabet
  constructor
  · rintro he i hi
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    exact dif_neg (by omega)
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨fun i => x.val i.val, Finset.mem_univ _, Subtype.ext (funext fun i => ?_)⟩
    change (if hi : i < n + 1 then x.val i else false) = x.val i
    split
    · rfl
    · exact (h i (by omega)).symm

theorem finiteCantorAlphabet_mono : Monotone finiteCantorAlphabet :=
  fun _ _ h _ he => mem_finiteCantorAlphabet.mpr fun i hi => mem_finiteCantorAlphabet.mp he i (h.trans_lt hi)

theorem finiteCantorAlphabet_exhausts (x : FiniteCantorLetter) : ∃ n, x ∈ finiteCantorAlphabet n :=
  x.property.imp (fun _ => mem_finiteCantorAlphabet.mpr)

structure ProjectionWord (α : Type*) where
  val : List α
  nonempty : val ≠ []

instance (α : Type*) : TopologicalSpace (ProjectionWord α) := ⊥
instance (α : Type*) : DiscreteTopology (ProjectionWord α) := ⟨rfl⟩

abbrev WordName (α : Type*) := ℕ → ProjectionWord α

def wordLength {α : Type*} (w : WordName α) (n : ℕ) : ℕ := (w n).val.length

theorem wordLength_pos {α : Type*} (w : WordName α) (n : ℕ) : 0 < wordLength w n :=
  List.length_pos_iff.mpr (w n).nonempty

noncomputable def wordEnds {α : Type*} (w : WordName α) : Increasing :=
  ⟨fun n => packedStart (wordLength w) (n + 1),
    fun _ _ h => packedStart_strictMono (wordLength_pos w) (Nat.succ_lt_succ h)⟩

noncomputable def wordObservation {α : Type*} [Inhabited α] (w : WordName α) (p : ℕ) : α :=
  let n := packedBlock (wordLength w) (wordLength_pos w) p
  (w n).val[p - packedStart (wordLength w) n]!

theorem wordObservation_at {α : Type*} [Inhabited α] (w : WordName α) (n : ℕ) (i : Fin (wordLength w n)) :
    wordObservation w (packedStart (wordLength w) n + i.val) = (w n).val[i.val]! := by
  have hb : packedBlock (wordLength w) (wordLength_pos w) (packedStart (wordLength w) n + i.val) = n := by
    apply packedBlock_eq_of_between (wordLength_pos w)
    · omega
    · rw [packedStart_succ]
      exact Nat.add_lt_add_left i.isLt _
  simp only [wordObservation, hb, Nat.add_sub_cancel_left]

theorem wordLength_prefix {α : Type*} {w u : WordName α} (n : ℕ)
    (he : ∀ k < n, w k = u k) : packedStart (wordLength w) n = packedStart (wordLength u) n := by
  unfold packedStart
  exact Finset.sum_congr rfl fun k hk => congrArg (fun p : ProjectionWord α => p.val.length)
    (he k (Finset.mem_range.mp hk))

theorem wordObservation_prefix {α : Type*} [Inhabited α] {w u : WordName α} (p : ℕ)
    (he : ∀ k ≤ p, w k = u k) : wordObservation w p = wordObservation u p := by
  let k := packedBlock (wordLength w) (wordLength_pos w) p
  have hk : k ≤ p := (index_le_packedStart (wordLength_pos w) _).trans
    (packedStart_packedBlock_le (wordLength_pos w) _)
  have hstart := wordLength_prefix k (fun j hj => he j (hj.le.trans hk))
  let j := packedColumn (wordLength w) (wordLength_pos w) p
  have here : p = packedStart (wordLength w) k + j.val := by
    dsimp [j, packedColumn]
    exact (Nat.add_sub_of_le (packedStart_packedBlock_le (wordLength_pos w) p)).symm
  have len : wordLength w k = wordLength u k := congrArg (fun v : ProjectionWord α => v.val.length) (he k hk)
  let i : Fin (wordLength u k) := ⟨j.val, len ▸ j.isLt⟩
  rw [here, wordObservation_at w k j]
  have there : packedStart (wordLength w) k + j.val = packedStart (wordLength u) k + i.val := by
    rw [hstart]
  rw [there, wordObservation_at u k i]
  exact congrArg (fun p : ProjectionWord α => p.val[j.val]!) (he k hk)

theorem wordName_finite_continuous {α A : Type*} [TopologicalSpace A]
    (g : WordName α → A) (N : ℕ) (hg : ∀ w u, (∀ k < N, w k = u k) → g w = g u) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hEq (k : ℕ) : ∀ᶠ u in nhds w, u k = w k :=
    (continuous_apply k).continuousAt (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton _))
  have h := Filter.eventually_all_finite (I := {k : ℕ | k < N}) (Set.finite_lt_nat N) |>.mpr
    (fun k _ => hEq k)
  exact continuousAt_const.congr (h.mono fun u hu => (hg u w hu).symm)

theorem wordEnds_continuous (α : Type*) : Continuous (wordEnds (α := α)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  apply wordName_finite_continuous _ (n + 1)
  intro w u h
  exact wordLength_prefix _ h





/-- Transpose the bits in a concatenation of finite-letter words. -/
noncomputable def namesToTags (w : WordName FiniteCantorLetter) (i : ℕ) : Cantor :=
  fun p => (wordObservation w p).val i

theorem namesToTags_continuous : Continuous namesToTags := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro p
  apply wordName_finite_continuous _ (p + 1)
  intro w u h
  exact congrArg (fun x : FiniteCantorLetter => x.val i)
    (wordObservation_prefix p (fun k hk => h k (Nat.lt_succ_of_le hk)))

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.RamseyWordProjection

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordUltrafilters
section






set_option autoImplicit false

open Set Filter

namespace HypersmoothCounterexamples.Comparisons

abbrev LocatedWord (A : Type*) := FreeMonoid (ℕ × Option A)

def fillLocatedWord {A : Type*} (a : A) : LocatedWord A →* LocatedWord A :=
  FreeMonoid.map fun p => (p.1,some (p.2.getD a))

def locatedTail {A : Type*} (L : ℕ → Finset A) (n : ℕ) : Set (LocatedWord A) :=
  {w | w.toList.Pairwise (fun p q => p.1 < q.1) ∧
    ∀ p ∈ w.toList, n ≤ p.1 ∧ ∀ a, p.2 = some a → a ∈ L p.1}

def locatedVariables {A : Type*} : Set (LocatedWord A) :=
  {w | ∃ p ∈ w.toList, p.2 = none}

def locatedTest {A : Type*} (L : ℕ → Finset A) (n : ℕ)
    (F : Finset A) (T : Finset (Set (LocatedWord A))) : Set (LocatedWord A) :=
  {w | w ∈ locatedTail L n ∧ w ∈ locatedVariables ∧
    ∀ a ∈ F, ∀ b ∈ F, ∀ C ∈ T, (fillLocatedWord a w ∈ C ↔ fillLocatedWord b w ∈ C)}

theorem eventually_available_letters {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (hAll : ∀ a, ∃ n, a ∈ L n) (F : Finset A) : ∃ n, F ⊆ L n := by
  choose n hn using hAll
  exact ⟨F.sup n,fun a ha => hL (Finset.le_sup ha) (hn a)⟩

theorem locatedTest_nonempty {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (hAll : ∀ a, ∃ n, a ∈ L n) (n : ℕ) (F : Finset A) (T : Finset (Set (LocatedWord A))) :
    (locatedTest L n F T).Nonempty := by
  classical
  obtain ⟨m,hm⟩ := eventually_available_letters hL hAll F
  obtain ⟨ι,hι,hLine⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension F (T → Bool)
  let e := Fintype.equivFin ι
  let B := max m n
  let mk (v : ι → Option F) : LocatedWord A :=
    FreeMonoid.ofList (List.ofFn (fun i : Fin (Fintype.card ι) =>
      (B+i.val,(v (e.symm i)).map Subtype.val)))
  let C (v : ι → F) (U : T) : Bool := decide (mk (some ∘ v) ∈ U.val)
  obtain ⟨l,c,hc⟩ := hLine C
  let w := mk l.idxFun
  have hLoc : w ∈ locatedTail L n := by
    constructor
    · change (List.ofFn _).Pairwise _
      rw [List.pairwise_ofFn]
      intro i j hij
      change B+i.val < B+j.val
      exact Nat.add_lt_add_left hij _
    · intro p hp
      change p ∈ List.ofFn _ at hp
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      constructor
      · have := le_max_right m n
        omega
      · intro a ha
        cases hvi : l.idxFun (e.symm i) with
        | none =>
          simp [hvi] at ha
        | some f =>
          simp only [hvi,Option.map_some,Option.some.injEq] at ha
          subst a
          exact hL (by have := le_max_left m n; omega) (hm f.property)
  have hVar : w ∈ locatedVariables := by
    obtain ⟨i,hi⟩ := l.proper
    let u := e i
    refine ⟨(B+u.val,(l.idxFun (e.symm u)).map Subtype.val),
      List.mem_ofFn.mpr ⟨u,rfl⟩,?_⟩
    simp [u,hi]
  have hFill (a : F) : fillLocatedWord a.val w = mk (some ∘ l a) := by
    apply FreeMonoid.toList.injective
    simp only [fillLocatedWord,FreeMonoid.toList_map,w,mk,FreeMonoid.toList_ofList,
      List.map_ofFn,List.ofFn_inj]
    funext i
    cases hli : l.idxFun (e.symm i) <;> simp [hli]
  refine ⟨w,hLoc,hVar,fun a ha b hb U hU => ?_⟩
  rw [hFill ⟨a,ha⟩,hFill ⟨b,hb⟩]
  have hcol := congrFun ((hc ⟨a,ha⟩).trans (hc ⟨b,hb⟩).symm) ⟨U,hU⟩
  simpa only [C,decide_eq_decide] using hcol

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

theorem ultrafilter_map_mul_of_monoidHom {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (U V : Ultrafilter M) :
    (U*V).map f = U.map f * V.map f := by
  apply Ultrafilter.coe_inj.mp
  apply Filter.ext'
  intro p
  simp only [Ultrafilter.coe_map,Filter.eventually_map,Ultrafilter.eventually_mul,map_mul]

theorem locatedTail_mul_large {A : Type*} (L : ℕ → Finset A)
    (U V : Ultrafilter (LocatedWord A))
    (hU : ∀ n, locatedTail L n ∈ U) (hV : ∀ n, locatedTail L n ∈ V) :
    ∀ n, locatedTail L n ∈ U*V := by
  intro n
  change ∀ᶠ w in ((U*V : Ultrafilter _) : Filter _), w ∈ locatedTail L n
  rw [Ultrafilter.eventually_mul]
  filter_upwards [hU n] with x hx
  let m := max n ((x.toList.map Prod.fst).foldr max 0 + 1)
  have hbound {i : ℕ × Option A} (hi : i ∈ x.toList) :
      i.1 ≤ (x.toList.map Prod.fst).foldr max 0 := by
    suffices hh : ∀ j ∈ x.toList.map Prod.fst, j ≤ (x.toList.map Prod.fst).foldr max 0 by
      exact hh _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    generalize x.toList.map Prod.fst = l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_max_left _ _
      · exact (ih j hj).trans (le_max_right _ _)
  filter_upwards [hV m] with y hy
  change _ ∧ _ at hx hy ⊢
  rw [FreeMonoid.toList_mul,List.pairwise_append]
  refine ⟨⟨hx.1,hy.1,fun i hi j hj => ?_⟩,fun p hp => ?_⟩
  · have hi' := hbound hi
    have hJ := (le_max_right n _).trans (hy.2 j hj).1
    omega
  · rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact hx.2 p hp
    · exact ⟨(le_max_left _ _).trans (hy.2 p hp).1,(hy.2 p hp).2⟩

theorem exists_located_substitution_ultrafilters {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a ∈ L n) :
    ∃ V W : Ultrafilter (LocatedWord A), (∀ n, locatedTail L n ∈ V) ∧
      locatedVariables ∈ V ∧ (∀ a, V.map (fillLocatedWord a) = W) ∧ W*W = W := by
  classical
  let Z (n : ℕ × Finset A × Finset (Set (LocatedWord A))) : Set (Ultrafilter (LocatedWord A)) :=
    {U | locatedTest L n.1 n.2.1 n.2.2 ∈ U}
  have hZ i : IsClosed (Z i) := ultrafilter_isClosed_basic _
  have hd : Directed (· ⊇ ·) Z := by
    rintro ⟨i,F,C⟩ ⟨j,G,D⟩
    refine ⟨⟨max i j,F∪G,C∪D⟩,fun U h => ?_,fun U h => ?_⟩
    · apply mem_of_superset h
      intro x hx
      exact ⟨⟨hx.1.1,fun p hp => ⟨(le_max_left _ _).trans (hx.1.2 p hp).1,(hx.1.2 p hp).2⟩⟩,
        hx.2.1,fun a ha b hb S hS => hx.2.2 a (Finset.mem_union_left _ ha) b
          (Finset.mem_union_left _ hb) S (Finset.mem_union_left _ hS)⟩
    · apply mem_of_superset h
      intro x hx
      exact ⟨⟨hx.1.1,fun p hp => ⟨(le_max_right _ _).trans (hx.1.2 p hp).1,(hx.1.2 p hp).2⟩⟩,
        hx.2.1,fun a ha b hb S hS => hx.2.2 a (Finset.mem_union_right _ ha) b
          (Finset.mem_union_right _ hb) S (Finset.mem_union_right _ hS)⟩
  have hz : (⋂ i, Z i).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z hd
      (fun i => let ⟨w,hw⟩ := locatedTest_nonempty hL hAll i.1 i.2.1 i.2.2; ⟨pure w,mem_pure.mpr hw⟩)
      (fun i => (hZ i).isCompact) hZ
  let S : Set (Ultrafilter (LocatedWord A)) :=
    {U | (∀ n, locatedTail L n ∈ U) ∧ locatedVariables ∈ U ∧
      ∀ a b : A, U.map (fillLocatedWord a) = U.map (fillLocatedWord b)}
  have hEq : S = ⋂ i, Z i := by
    ext U
    rw [Set.mem_iInter]
    constructor
    · intro h i
      have hTests : ∀ a b : A, ∀ C : Set (LocatedWord A),
          {w | (fillLocatedWord a w ∈ C ↔ fillLocatedWord b w ∈ C)} ∈ U := by
        intro a b C
        have he : (fillLocatedWord a ⁻¹' C ∈ U) ↔ (fillLocatedWord b ⁻¹' C ∈ U) := by
          change C ∈ U.map (fillLocatedWord a) ↔ C ∈ U.map (fillLocatedWord b)
          rw [h.2.2 a b]
        by_cases hA : fillLocatedWord a ⁻¹' C ∈ U
        · exact mem_of_superset (inter_mem hA (he.mp hA)) (fun w hw => iff_of_true hw.1 hw.2)
        · exact mem_of_superset (inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr hA)
            (Ultrafilter.compl_mem_iff_notMem.mpr (mt he.mpr hA))) (fun w hw => iff_of_false hw.1 hw.2)
      have hF : {w | ∀ a ∈ i.2.1, ∀ b ∈ i.2.1, ∀ C ∈ i.2.2,
          fillLocatedWord a w ∈ C ↔ fillLocatedWord b w ∈ C} ∈ U := by
        apply (Filter.eventually_all_finset i.2.1).mpr
        intro a ha
        apply (Filter.eventually_all_finset i.2.1).mpr
        intro b hb
        apply (Filter.eventually_all_finset i.2.2).mpr
        intro C hC
        exact hTests a b C
      exact inter_mem (h.1 i.1) (inter_mem h.2.1 hF)
    · intro h
      refine ⟨fun n => mem_of_superset (h ⟨n,∅,∅⟩) (fun _ hx => hx.1),
        mem_of_superset (h ⟨0,∅,∅⟩) (fun _ hx => hx.2.1),fun a b => ?_⟩
      apply Ultrafilter.coe_inj.mp
      ext C
      change fillLocatedWord a ⁻¹' C ∈ U ↔ fillLocatedWord b ⁻¹' C ∈ U
      have he := h ⟨0,{a,b},{C}⟩
      constructor
      · intro hA
        exact mem_of_superset (inter_mem he hA) (fun w hw =>
          (hw.1.2.2 a (by simp) b (by simp) C (by simp)).mp hw.2)
      · intro hB
        exact mem_of_superset (inter_mem he hB) (fun w hw =>
          (hw.1.2.2 a (by simp) b (by simp) C (by simp)).mpr hw.2)
  have hC : IsClosed S := hEq ▸ isClosed_iInter hZ
  have hMul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S := by
    intro x hx y hy
    refine ⟨locatedTail_mul_large L x y hx.1 hy.1,?_,fun a b => ?_⟩
    · change ∀ᶠ w in (x*y).toFilter, w ∈ locatedVariables (A := A)
      rw [Ultrafilter.eventually_mul]
      filter_upwards [hx.2.1] with p hp
      exact Filter.Eventually.of_forall fun q => by
        obtain ⟨i,hi,hv⟩ := hp
        exact ⟨i,by simpa [FreeMonoid.toList_mul] using (List.mem_append_left q.toList hi),hv⟩
    · rw [ultrafilter_map_mul_of_monoidHom,ultrafilter_map_mul_of_monoidHom,hx.2.2 a b,hy.2.2 a b]
  obtain ⟨V,hV,hVV⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left S (hEq.symm ▸ hz) hC.isCompact hMul
  let a₀ : A := Classical.choice inferInstance
  let W := V.map (fillLocatedWord a₀)
  refine ⟨V,W,hV.1,hV.2.1,fun a => hV.2.2 a a₀,?_⟩
  rw [← ultrafilter_map_mul_of_monoidHom,hVV]

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordUltrafilters

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordSpan
section



set_option autoImplicit false

open Set Filter

namespace HypersmoothCounterexamples.Comparisons

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

def wordSupportBound {A : Type*} (w : LocatedWord A) : ℕ :=
  (w.toList.map Prod.fst).foldr max 0+1

theorem lt_wordSupportBound {A : Type*} {w : LocatedWord A}
    {p : ℕ × Option A} (h : p ∈ w.toList) : p.1 < wordSupportBound w := by
  have hh : ∀ l : List ℕ, ∀ j ∈ l, j ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_max_left _ _
      · exact (ih j hj).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le <| hh _ _ (List.mem_map.mpr ⟨p,h,rfl⟩)

def locatedFiniteSpan {A : Type*} (L : ℕ → Finset A) (x : ℕ → LocatedWord A) (n : ℕ) :
    Set (LocatedWord A) :=
  {w | ∃ s : List (ℕ × A), s ≠ [] ∧ s.Pairwise (fun p q => p.1 < q.1) ∧
    (∀ p ∈ s, n ≤ p.1 ∧ p.2 ∈ L p.1) ∧
    w = (s.map fun p => fillLocatedWord p.2 (x p.1)).prod}

theorem exists_located_homogeneous_span {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a ∈ L n)
    (q : LocatedWord A → Bool) (lower : ℕ) :
    ∃ (x : ℕ → LocatedWord A) (b : Bool),
      (∀ n, x n ∈ locatedTail L (lower+n) ∧ x n ∈ locatedVariables) ∧
      (∀ i j, i<j → ∀ a ∈ (x i).toList, ∀ b ∈ (x j).toList, a.1 < b.1) ∧
      ∀ w ∈ locatedFiniteSpan L x 0, q w = b := by
  classical
  obtain ⟨V,W,hVt,hVv,hMaps,hWW⟩ := exists_located_substitution_ultrafilters L hL hAll
  let good (b : Bool) : Set (LocatedWord A) := {w | q w=b}
  have hB : ∃ b : Bool, good b ∈ W := by
    by_cases h : good false ∈ W
    · exact ⟨false,h⟩
    · refine ⟨true,mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr h) ?_⟩
      intro w hw
      change ¬ q w = false at hw
      cases hq : q w <;> simp_all [good]
  obtain ⟨b,hB⟩ := hB
  let GoodState := ℕ × {C : Set (LocatedWord A) // C ∈ W}
  have pick (n : ℕ) (s : GoodState) :
      ∃ x : LocatedWord A, x ∈ locatedTail L (max (lower+n) s.1) ∧ x ∈ locatedVariables ∧
      ∀ a ∈ L n, (fillLocatedWord a x ∈ s.2.val ∧
        {t | fillLocatedWord a x*t ∈ s.2.val} ∈ W) := by
    let D := {u : LocatedWord A | u∈s.2.val ∧ {t | u*t∈s.2.val}∈W}
    have hTail : {u | {t | u*t∈s.2.val}∈W} ∈ W := by
      exact (congrArg (fun U : Ultrafilter (LocatedWord A) => s.2.val ∈ U) hWW).mpr s.2.property
    have hD : D∈W := inter_mem s.2.property hTail
    have hAll : {x | ∀ a ∈ L n, fillLocatedWord a x∈D} ∈ V := by
      apply (Filter.eventually_all_finset (L n)).mpr
      intro a _
      change D ∈ V.map (fillLocatedWord a)
      rwa [hMaps]
    exact Ultrafilter.nonempty_of_mem (inter_mem (hVt _) (inter_mem hVv hAll))
  let elm (n : ℕ) (s : GoodState) := (pick n s).choose
  have hElm (n : ℕ) (s : GoodState) := (pick n s).choose_spec
  let step (n : ℕ) (s : GoodState) : GoodState := ⟨
    max s.1 (wordSupportBound (elm n s)),
    ⟨s.2.val ∩ {t | ∀ a ∈ L n, fillLocatedWord a (elm n s)*t ∈ s.2.val}, by
      apply inter_mem s.2.property
      apply (Filter.eventually_all_finset (L n)).mpr
      exact fun a ha => (hElm n s).2.2 a ha |>.2⟩⟩
  let S : ℕ → GoodState := Nat.rec (lower,⟨good b,hB⟩) step
  let x (n : ℕ) := elm n (S n)
  let P (n : ℕ) : Set (LocatedWord A) := (S n).2.val
  have hMono : Monotone (fun n => (S n).1) := monotone_nat_of_le_succ fun _ => le_max_left _ _
  have hP : Antitone P := antitone_nat_of_succ_le fun _ => inter_subset_left
  have hStep (n : ℕ) {t : LocatedWord A} (ht : t ∈ P (n+1)) (a : A) (ha : a∈L n) :
      fillLocatedWord a (x n)*t ∈ P n := ht.2 a ha
  have hX (n : ℕ) (a : A) (ha : a∈L n) : fillLocatedWord a (x n) ∈ P n :=
    (hElm n (S n)).2.2 a ha |>.1
  refine ⟨x,b,fun n => ?_,fun i j hij a ha d hd => ?_,?_⟩
  · obtain ⟨ht,hv,_⟩ := hElm n (S n)
    exact ⟨⟨ht.1,fun p hp => ⟨(le_max_left _ _).trans (ht.2 p hp).1,(ht.2 p hp).2⟩⟩,hv⟩
  · have hNext : wordSupportBound (x i) ≤ (S (i+1)).1 := le_max_right _ _
    have hJ := (le_max_right (lower+j) (S j).1).trans ((hElm j (S j)).1.2 d hd).1
    exact (lt_wordSupportBound ha).trans_le (hNext.trans ((hMono (Nat.succ_le_of_lt hij)).trans hJ))
  · intro w hw
    obtain ⟨s,hs,hOrder,hAllow,rfl⟩ := hw
    have claim (s : List (ℕ × A)) (hs : s≠[]) (hOrder : s.Pairwise (fun p q => p.1<q.1))
        (n : ℕ) (hAllow : ∀ p ∈ s, n ≤ p.1 ∧ p.2∈L p.1) :
        (s.map fun p => fillLocatedWord p.2 (x p.1)).prod ∈ P n := by
      induction s generalizing n with
      | nil => exact (hs rfl).elim
      | cons p s ih =>
        have hAt := hAllow p List.mem_cons_self
        apply hP hAt.1
        by_cases hs' : s=[]
        · subst s
          simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
          exact hX p.1 p.2 hAt.2
        · rw [List.map_cons,List.prod_cons]
          have hTail (q : ℕ × A) (hq : q ∈ s) : p.1+1 ≤ q.1 ∧ q.2 ∈ L q.1 :=
            ⟨Nat.succ_le_of_lt ((List.pairwise_cons.mp hOrder).1 q hq),
              (hAllow q (List.mem_cons_of_mem _ hq)).2⟩
          exact hStep p.1 (ih hs' (List.pairwise_cons.mp hOrder).2 (p.1+1) hTail) p.2 hAt.2
    exact claim s hs hOrder 0 hAllow

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordSpan

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordModel
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def locatedWordBefore {A : Type*} (u v : LocatedWord A) : Prop :=
  ∀ a ∈ u.toList, ∀ b ∈ v.toList, a.1<b.1

def locatedConstant {A : Type*} : Set (LocatedWord A) :=
  {w | ∀ p ∈ w.toList, p.2 ≠ none}

def specializeLocated {A : Type*} (a : Option A) (w : LocatedWord A) : LocatedWord A :=
  a.elim w (fun z => fillLocatedWord z w)

def expandLocated {A : Type*} (x : ℕ → LocatedWord A) :
    LocatedWord A →* LocatedWord A :=
  FreeMonoid.lift (fun q : ℕ × Option A => specializeLocated q.2 (x q.1))

theorem expandLocated_toList {A : Type*} (x : ℕ → LocatedWord A) (w : LocatedWord A) :
    (expandLocated x w).toList =
      w.toList.flatMap (fun p => (specializeLocated p.2 (x p.1)).toList) := by
  have h (v : List (ℕ × Option A)) :
      (expandLocated x (FreeMonoid.ofList v)).toList =
        v.flatMap (fun p => (specializeLocated p.2 (x p.1)).toList) := by
    induction v with
    | nil => simp [expandLocated]
    | cons p ps ih =>
      change (expandLocated x (FreeMonoid.of p * FreeMonoid.ofList ps)).toList = _
      rw [map_mul,FreeMonoid.toList_mul,ih]
      rfl
  simpa using h w.toList

theorem specializeLocated_positions {A : Type*} (a : Option A) (w : LocatedWord A) :
    (specializeLocated a w).toList.map Prod.fst = w.toList.map Prod.fst := by
  cases a <;> simp [specializeLocated,fillLocatedWord,List.map_map,Function.comp_def]

theorem fillLocatedWord_has_no_variable {A : Type*} (a : A) (w : LocatedWord A) :
    fillLocatedWord a w ∈ locatedConstant := by
  intro p hp
  rw [show (fillLocatedWord a w).toList = w.toList.map (fun p => (p.1,some (p.2.getD a))) by rfl] at hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  simp

theorem specializeLocated_nonempty {A : Type*} (a : Option A) {w : LocatedWord A}
    (h : w.toList ≠ []) : (specializeLocated a w).toList ≠ [] := by
  intro he
  have heq := specializeLocated_positions a w
  rw [he,List.map_nil,eq_comm,List.map_eq_nil_iff] at heq
  exact h heq

theorem expandLocated_nonempty {A : Type*} {x : ℕ → LocatedWord A}
    (hx : ∀ n, (x n).toList ≠ []) {w : LocatedWord A}
    (hw : w.toList ≠ []) : (expandLocated x w).toList ≠ [] := by
  intro he
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hw
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (specializeLocated_nonempty p.2 (hx p.1))
  have h : q ∈ (expandLocated x w).toList := by
    rw [expandLocated_toList,List.mem_flatMap]
    exact ⟨p,hp,hq⟩
  simp [he] at h

theorem expandLocated_variables {A : Type*} {x : ℕ → LocatedWord A}
    (hx : ∀ i, x i ∈ locatedVariables) {w : LocatedWord A}
    (hw : w ∈ locatedVariables) : expandLocated x w ∈ locatedVariables := by
  obtain ⟨a,ha,ha0⟩ := hw
  obtain ⟨b,hb,hb0⟩ := hx a.1
  refine ⟨b,?_,hb0⟩
  rw [expandLocated_toList,List.mem_flatMap]
  exact ⟨a,ha,by simpa [specializeLocated,ha0] using hb⟩

theorem expandLocated_const {A : Type*} (x : ℕ → LocatedWord A) {w : LocatedWord A}
    (hw : w ∈ locatedConstant) : expandLocated x w ∈ locatedConstant := by
  intro q hq
  rw [expandLocated_toList,List.mem_flatMap] at hq
  obtain ⟨p,hp,hq⟩ := hq
  have hp0 := hw p hp
  cases ho : p.2 with
  | none => exact (hp0 ho).elim
  | some a =>
    exact fillLocatedWord_has_no_variable a (x p.1) q (by simpa [specializeLocated,ho] using hq)

theorem fillLocatedWord_idem {A : Type*} (a b : A) (w : LocatedWord A) :
    fillLocatedWord a (fillLocatedWord b w) = fillLocatedWord b w := by
  apply FreeMonoid.toList.injective
  simp [fillLocatedWord,List.map_map,Function.comp_def]

theorem fillLocatedWord_expand {A : Type*} (a : A) (x : ℕ → LocatedWord A) (w : LocatedWord A) :
    fillLocatedWord a (expandLocated x w) = expandLocated x (fillLocatedWord a w) := by
  have h : (fillLocatedWord a).comp (expandLocated x) =
      (expandLocated x).comp (fillLocatedWord a) := by
    apply FreeMonoid.hom_eq
    intro p
    simp only [MonoidHom.comp_apply,expandLocated,FreeMonoid.lift_eval_of,fillLocatedWord,
      FreeMonoid.map_of]
    change fillLocatedWord a (specializeLocated p.2 (x p.1)) =
      specializeLocated (some (p.2.getD a)) (x p.1)
    cases p.2 <;> simp [specializeLocated,fillLocatedWord_idem]
  exact congrFun (congrArg DFunLike.coe h) w

theorem expandLocated_expand {A : Type*} (x y : ℕ → LocatedWord A) (w : LocatedWord A) :
    expandLocated x (expandLocated y w) = expandLocated (fun n => expandLocated x (y n)) w := by
  have h : (expandLocated x).comp (expandLocated y) =
      expandLocated (fun n => expandLocated x (y n)) := by
    apply FreeMonoid.hom_eq
    intro p
    simp only [MonoidHom.comp_apply,expandLocated,FreeMonoid.lift_eval_of]
    change expandLocated x (specializeLocated p.2 (y p.1)) =
      specializeLocated p.2 (expandLocated x (y p.1))
    cases p.2 <;> simp [specializeLocated,fillLocatedWord_expand]
  exact congrFun (congrArg DFunLike.coe h) w

structure LocatedWordSequence (A : Type*) where
  word : ℕ → LocatedWord A
  nonempty : ∀ n, (word n).toList ≠ []
  ordered : ∀ n, (word n).toList.Pairwise (fun a b => a.1 < b.1)
  separated : ∀ i j, i<j → locatedWordBefore (word i) (word j)

def IsVariableWordSequence {A : Type*} (x : LocatedWordSequence A) : Prop :=
  ∀ n, x.word n ∈ locatedVariables

def IsConstantWordSequence {A : Type*} (x : LocatedWordSequence A) : Prop :=
  ∀ n, x.word n ∈ locatedConstant

def LocatedWordReduction {A : Type*} (L : ℕ → Finset A) (x y : LocatedWordSequence A) : Prop :=
  ∃ z : LocatedWordSequence A, (∀ n, z.word n ∈ locatedTail L n) ∧
    ∀ n, expandLocated x.word (z.word n) = y.word n

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordModel

-- BEGIN RETAINED MODULE ComparisonProof.RamseyWordTags
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def locatedTemplate (X : LocatedWordSequence FiniteCantorLetter) : WordName (ℕ × Option FiniteCantorLetter) :=
  fun n => ⟨(X.word n).toList.map (fun v => (n, v.2)), by simpa using X.nonempty n⟩

noncomputable def tagFromTemplate (X : LocatedWordSequence FiniteCantorLetter) (i : ℕ) (r : Cantor) : Cantor :=
  fun p =>
    let v := wordObservation (locatedTemplate X) p
    match v.2 with
    | some w => w.val i
    | none => if i ≤ v.1 then r (v.1-i) else false

theorem tagFromTemplate_continuous (X : LocatedWordSequence FiniteCantorLetter) (i : ℕ) :
    Continuous (tagFromTemplate X i) := by
  apply continuous_pi
  intro p
  simp only [tagFromTemplate]
  generalize wordObservation (locatedTemplate X) p = a
  rcases a with ⟨n,w⟩
  cases w with
  | none =>
    by_cases h : i ≤ n
    · simpa [tagFromTemplate, h] using (continuous_apply (n - i) : Continuous (fun r : Cantor => r _))
    · simpa [tagFromTemplate, h] using (continuous_const : Continuous (fun _ : Cantor => false))
  | some w => exact continuous_const

theorem tagFromTemplate_injective (X : LocatedWordSequence FiniteCantorLetter)
    (hX : IsVariableWordSequence X) (i : ℕ) : Function.Injective (tagFromTemplate X i) := by
  intro r s eq
  funext j
  let n := i + j
  obtain ⟨pos, hpos, hn⟩ := hX n
  have he : (n, none) ∈ (locatedTemplate X n).val := List.mem_map.mpr ⟨pos, hpos, by simp [hn]⟩
  obtain ⟨l, hl, e⟩ := List.mem_iff_getElem.mp he
  let L : Fin (wordLength (locatedTemplate X) n) := ⟨l, hl⟩
  let p := packedStart (wordLength (locatedTemplate X)) n + L.val
  have obs : wordObservation (locatedTemplate X) p = (n, none) := by
    dsimp only [p]
    rw [wordObservation_at (locatedTemplate X) n L]
    simpa only [L, getElem!_pos (locatedTemplate X n).val l hl] using e
  have h := congrFun eq p
  simp only [tagFromTemplate, obs] at h
  simpa [n, Nat.le_add_right] using h

noncomputable def tagsOfVariableWords (X : LocatedWordSequence FiniteCantorLetter) (hX : IsVariableWordSequence X) : TagRectangle :=
  ⟨tagFromTemplate X, fun i => ((tagFromTemplate_continuous X i).isClosedEmbedding
    (tagFromTemplate_injective X hX i)).isEmbedding⟩

def replacementLetter (r : ℕ → Cantor) (n : ℕ) : FiniteCantorLetter :=
  ⟨fun i => if i ≤ n then r i (n-i) else false, ⟨n, fun i hi => if_neg (not_le_of_gt hi)⟩⟩

theorem replacementLetter_mem (r : ℕ → Cantor) (n : ℕ) : replacementLetter r n ∈ finiteCantorAlphabet n :=
  mem_finiteCantorAlphabet.mpr fun _ hi => if_neg (not_le_of_gt hi)

def wordFilled (X : LocatedWordSequence FiniteCantorLetter) (r : ℕ → Cantor) : WordName FiniteCantorLetter :=
  fun n => ⟨(X.word n).toList.map (fun p => p.2.getD (replacementLetter r n)), by simpa using X.nonempty n⟩

theorem wordFilled_length (X : LocatedWordSequence FiniteCantorLetter) (r : ℕ → Cantor) :
    wordLength (wordFilled X r) = wordLength (locatedTemplate X) := by
  funext n
  simp [wordLength, wordFilled, locatedTemplate]

theorem wordFilled_tags (X : LocatedWordSequence FiniteCantorLetter) (r : ℕ → Cantor) :
    namesToTags (wordFilled X r) = fun i => tagFromTemplate X i (r i) := by
  funext i p
  let t := locatedTemplate X
  let w := wordFilled X r
  let n := packedBlock (wordLength t) (wordLength_pos t) p
  let k := packedColumn (wordLength t) (wordLength_pos t) p
  have position : p = packedStart (wordLength t) n + k.val := by
    dsimp only [k, n, packedColumn]
    exact (Nat.add_sub_of_le (packedStart_packedBlock_le (wordLength_pos t) p)).symm
  have hlen : wordLength w = wordLength t := wordFilled_length X r
  let l : Fin (wordLength w n) := ⟨k.val, by rw [hlen]; exact k.isLt⟩
  have eq₁ : wordObservation t p = (t n).val[k.val]! := by
    exact (congrArg (wordObservation t) position).trans (wordObservation_at t n k)
  have eq₂ : wordObservation w p = (w n).val[k.val]! := by
    have position' : p = packedStart (wordLength w) n + l.val := by simpa only [hlen] using position
    exact (congrArg (wordObservation w) position').trans (wordObservation_at w n l)
  have lt : k.val < (X.word n).toList.length := by simpa [t, wordLength, locatedTemplate] using k.isLt
  have lt₁ : k.val < (t n).val.length := k.isLt
  have lt₂ : k.val < (w n).val.length := l.isLt
  let x := (X.word n).toList[k.val]'lt
  have read₁ : (t n).val[k.val]! = (n, x.2) := by
    rw [getElem!_pos (t n).val k.val lt₁]
    exact List.getElem_map _
  have read₂ : (w n).val[k.val]! = x.2.getD (replacementLetter r n) := by
    rw [getElem!_pos (w n).val k.val lt₂]
    exact List.getElem_map _
  change (wordObservation w p).val i =
    match (wordObservation t p).2 with
    | some u => u.val i
    | none => if i ≤ (wordObservation t p).1 then r i ((wordObservation t p).1-i) else false
  rw [eq₁, eq₂, read₁, read₂]
  cases x.2 <;> simp [replacementLetter]

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.RamseyWordTags

-- BEGIN RETAINED MODULE ComparisonProof.RamseyWordRegroup
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def wordSegment {α : Type*} (w : WordName α) (a len : ℕ) : List α :=
  (List.range' a len).flatMap fun j => (w j).val

def wordsInitial {α : Type*} (w : WordName α) (n : ℕ) : List α := wordSegment w 0 n

theorem wordSegment_add {α : Type*} (w : WordName α) (a m n : ℕ) :
    wordSegment w a (m + n) = wordSegment w a m ++ wordSegment w (a + m) n := by
  simp only [wordSegment, ← List.range'_append_1, List.flatMap_append]

theorem wordSegment_one {α : Type*} (w : WordName α) (a : ℕ) : wordSegment w a 1 = (w a).val := by
  simp [wordSegment, List.range'_1_concat]

theorem wordsInitial_succ {α : Type*} (w : WordName α) (n : ℕ) :
    wordsInitial w (n + 1) = wordsInitial w n ++ (w n).val := by
  simp [wordsInitial, wordSegment_add, wordSegment_one]

theorem wordsInitial_length {α : Type*} (w : WordName α) (n : ℕ) :
    (wordsInitial w n).length = packedStart (wordLength w) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordsInitial_succ, packedStart_succ, ih, wordLength]

theorem wordObservation_eq_initial {α : Type*} [Inhabited α] (w : WordName α) (p n : ℕ)
    (h : p < packedStart (wordLength w) n) : wordObservation w p = (wordsInitial w n)[p]! := by
  let k := packedBlock (wordLength w) (wordLength_pos w) p
  have kp : packedStart (wordLength w) k ≤ p := packedStart_packedBlock_le (wordLength_pos w) p
  have kl : k < n := by
    by_contra! hk
    exact (not_lt_of_ge (((packedStart_strictMono (wordLength_pos w)).monotone hk).trans kp)) h
  have hk' : p < packedStart (wordLength w) (k + 1) := lt_packedBlock_succ (wordLength_pos w) p
  have split : wordsInitial w n = wordsInitial w (k + 1) ++ wordSegment w (k + 1) (n - (k + 1)) := by
    simpa only [wordsInitial, zero_add, Nat.add_sub_of_le (Nat.succ_le_of_lt kl)] using
      wordSegment_add w 0 (k + 1) (n - (k + 1))
  rw [split, getElem!_def, List.getElem?_append_left (by simpa only [wordsInitial_length] using hk')]
  rw [wordsInitial_succ, List.getElem?_append_right (by simpa only [wordsInitial_length] using kp)]
  simp only [wordObservation, k, wordsInitial_length, getElem!_def]

def regroupWords {α : Type*} (w : WordName α) (a : ℕ → ℕ) (ha : StrictMono a) : WordName α :=
  fun n => ⟨wordSegment w (a n) (a (n+1) - a n), by
    have hStep : a n < a (n+1) := ha (Nat.lt_succ_self n)
    obtain ⟨t, ht⟩ : ∃ t, a (n+1) - a n = 1 + t :=
      ⟨a (n+1) - a n - 1, by omega⟩
    rw [ht, wordSegment_add, wordSegment_one]
    simp [(w (a n)).nonempty]⟩

theorem regroupWords_initial {α : Type*} (w : WordName α) (a : ℕ → ℕ) (ha : StrictMono a)
    (h0 : a 0 = 0) (n : ℕ) : wordsInitial (regroupWords w a ha) n = wordsInitial w (a n) := by
  induction n with
  | zero =>
    rw [h0]
    rfl
  | succ n ih =>
    rw [wordsInitial_succ, ih]
    have eq : a n + (a (n + 1) - a n) = a (n + 1) := Nat.add_sub_of_le (ha.monotone (by omega))
    simpa only [regroupWords, wordsInitial, zero_add, eq] using
      (wordSegment_add w 0 (a n) (a (n + 1) - a n)).symm

theorem regroupWords_start {α : Type*} (w : WordName α) (a : ℕ → ℕ) (ha : StrictMono a)
    (h0 : a 0 = 0) (n : ℕ) : packedStart (wordLength (regroupWords w a ha)) n = packedStart (wordLength w) (a n) := by
  simpa only [wordsInitial_length] using congrArg List.length (regroupWords_initial w a ha h0 n)

theorem regroupWords_observation {α : Type*} [Inhabited α] (w : WordName α) (a : ℕ → ℕ) (ha : StrictMono a)
    (h0 : a 0 = 0) (p : ℕ) : wordObservation (regroupWords w a ha) p = wordObservation w p := by
  let w' := regroupWords w a ha
  have pos : p < packedStart (wordLength w') (p + 1) :=
    (Nat.lt_succ_self p).trans_le (index_le_packedStart (wordLength_pos w') (p + 1))
  have pos' : p < packedStart (wordLength w) (a (p + 1)) := by
    rwa [← regroupWords_start w a ha h0]
  rw [wordObservation_eq_initial w' p (p+1) pos, wordObservation_eq_initial w p (a (p+1)) pos']
  exact congrArg (fun l : List α => l[p]!) (regroupWords_initial w a ha h0 (p+1))

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.RamseyWordRegroup

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordRefinements
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem specializeLocated_position {A : Type*} (a : Option A) {w : LocatedWord A}
    {p : ℕ × Option A} (hp : p ∈ (specializeLocated a w).toList) :
    ∃ q ∈ w.toList, p.1 = q.1 := by
  have he : p.1 ∈ (specializeLocated a w).toList.map Prod.fst := List.mem_map.mpr ⟨p,hp,rfl⟩
  rw [specializeLocated_positions] at he
  obtain ⟨q,hq,hq'⟩ := List.mem_map.mp he
  exact ⟨q,hq,hq'.symm⟩

theorem specializeLocated_ordered {A : Type*} (a : Option A) (w : LocatedWord A)
    (hw : w.toList.Pairwise (fun p q => p.1 < q.1)) :
    (specializeLocated a w).toList.Pairwise (fun p q => p.1 < q.1) := by
  rw [← List.pairwise_map (f := Prod.fst) (R := (·<·))] at hw ⊢
  simpa only [specializeLocated_positions] using hw

theorem expandLocated_ordered {A : Type*} (x : LocatedWordSequence A) (w : LocatedWord A)
    (hw : w.toList.Pairwise (fun p q => p.1 < q.1)) :
    (expandLocated x.word w).toList.Pairwise (fun p q => p.1 < q.1) := by
  rw [expandLocated_toList]
  generalize w.toList = v at hw ⊢
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.flatMap_cons,List.pairwise_append]
    obtain ⟨hHere,hTail⟩ := List.pairwise_cons.mp hw
    refine ⟨specializeLocated_ordered a.2 _ (x.ordered _),ih hTail,fun p hp q hq => ?_⟩
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p',hp',he₁⟩ := specializeLocated_position a.2 hp
    obtain ⟨q',hq',he₂⟩ := specializeLocated_position b.2 hq
    rw [he₁,he₂]
    exact x.separated _ _ (hHere b hb) p' hp' q' hq'

theorem expandLocated_before {A : Type*} (x : LocatedWordSequence A) {v w : LocatedWord A}
    (h : locatedWordBefore v w) :
    locatedWordBefore (expandLocated x.word v) (expandLocated x.word w) := by
  intro p hp q hq
  rw [expandLocated_toList,List.mem_flatMap] at hp hq
  obtain ⟨a,ha,hp⟩ := hp
  obtain ⟨b,hb,hq⟩ := hq
  obtain ⟨p',hp',he₁⟩ := specializeLocated_position a.2 hp
  obtain ⟨q',hq',he₂⟩ := specializeLocated_position b.2 hq
  rw [he₁,he₂]
  exact x.separated _ _ (h a ha b hb) p' hp' q' hq'

def LocatedWordSequence.expand {A : Type*} (x y : LocatedWordSequence A) :
    LocatedWordSequence A where
  word n := expandLocated x.word (y.word n)
  nonempty n := expandLocated_nonempty x.nonempty (y.nonempty n)
  ordered n := expandLocated_ordered x _ (y.ordered n)
  separated i j h := expandLocated_before x (y.separated i j h)

theorem LocatedWordSequence.mem_ge {A : Type*} (x : LocatedWordSequence A)
    (n : ℕ) {p : ℕ × Option A} (hp : p ∈ (x.word n).toList) : n ≤ p.1 := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (x.nonempty n)
    exact (Nat.succ_le_succ (ih hq)).trans (x.separated _ _ (Nat.lt_succ_self _) q hq p hp)

theorem expandLocated_valid {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (x : LocatedWordSequence A) (hx : ∀ n, x.word n ∈ locatedTail L n)
    {n : ℕ} {v : LocatedWord A} (hv : v ∈ locatedTail L n) :
    expandLocated x.word v ∈ locatedTail L n := by
  refine ⟨expandLocated_ordered x _ hv.1,fun p hp => ?_⟩
  rw [expandLocated_toList,List.mem_flatMap] at hp
  obtain ⟨q,hq,hp⟩ := hp
  have hqA := hv.2 q hq
  cases hSome : q.2 with
  | none =>
    have hp' : p ∈ (x.word q.1).toList := by simpa [specializeLocated,hSome] using hp
    exact ⟨hqA.1.trans ((hx _).2 _ hp').1,((hx _).2 _ hp').2⟩
  | some a =>
    rw [specializeLocated,hSome] at hp
    change p ∈ (fillLocatedWord a (x.word q.1)).toList at hp
    rw [show (fillLocatedWord a (x.word q.1)).toList =
      (x.word q.1).toList.map (fun p => (p.1,some (p.2.getD a))) by rfl] at hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    have hrA := (hx q.1).2 r hr
    refine ⟨hqA.1.trans hrA.1,fun b hb => ?_⟩
    simp only [Option.some.injEq] at hb
    subst b
    cases ho : r.2 with
    | none => simpa only [ho,Option.getD_none] using hL hrA.1 (hqA.2 a hSome)
    | some z => simpa only [ho,Option.getD_some] using hrA.2 z ho

theorem LocatedWordReduction.trans {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {x y z : LocatedWordSequence A} (hxy : LocatedWordReduction L x y)
    (hyz : LocatedWordReduction L y z) : LocatedWordReduction L x z := by
  obtain ⟨p,hp,hxy⟩ := hxy
  obtain ⟨q,hq,hyz⟩ := hyz
  refine ⟨p.expand q,fun n => expandLocated_valid hL p hp (hq n),fun n => ?_⟩
  rw [← hyz n]
  change expandLocated x.word (expandLocated p.word (q.word n)) = _
  rw [expandLocated_expand,show (fun n => expandLocated x.word (p.word n)) = y.word from funext hxy]

theorem expandLocated_span {A : Type*} {L : ℕ → Finset A}
    (x y : LocatedWordSequence A) {w : LocatedWord A} {n : ℕ}
    (h : w ∈ locatedFiniteSpan L (x.expand y).word n) :
    ∃ v ∈ locatedFiniteSpan L y.word n, expandLocated x.word v = w := by
  obtain ⟨s,hs,hOrder,hL,rfl⟩ := h
  refine ⟨(s.map fun p => fillLocatedWord p.2 (y.word p.1)).prod,⟨s,hs,hOrder,hL,rfl⟩,?_⟩
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact (fillLocatedWord_expand p.2 x.word _).symm

theorem exists_homogeneous_locatedReduction {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a ∈ L n)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x)
    (lower : ℕ) (f : LocatedWord A → Bool) :
    ∃ (z : LocatedWordSequence A) (b : Bool),
      (∀ n, z.word n ∈ locatedTail L (lower+n)) ∧
      IsVariableWordSequence (x.expand z) ∧
      ∀ w ∈ locatedFiniteSpan L (x.expand z).word 0, f w = b := by
  obtain ⟨z,b,hz,hOrder,hColor⟩ :=
    exists_located_homogeneous_span L hL hAll (f ∘ expandLocated x.word) lower
  let Z : LocatedWordSequence A :=
    ⟨z,fun n h => by simpa [h,locatedVariables] using (hz n).2,
      fun n => (hz n).1.1,hOrder⟩
  refine ⟨Z,b,fun n => (hz n).1,fun n => expandLocated_variables hx (hz n).2,fun w hw => ?_⟩
  obtain ⟨v,hv,he⟩ := expandLocated_span x Z hw
  exact he ▸ hColor v hv

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordRefinements

-- BEGIN RETAINED MODULE ComparisonProof.RamseyWordRectangle
section



set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

private theorem projectionWord_ext {α : Type*} {u v : ProjectionWord α}
    (h : u.val=v.val) : u=v := by
  cases u
  cases v
  cases h
  rfl

def stripLocatedWords (X : LocatedWordSequence FiniteCantorLetter) : WordName FiniteCantorLetter :=
  fun n => ⟨(X.word n).toList.map (fun p => p.2.getD default), by simpa using X.nonempty n⟩

def locatedGrouping (r : ℕ → Cantor) (a : ℕ → ℕ) (ha : StrictMono a) (_h0 : a 0 = 0) :
    LocatedWordSequence FiniteCantorLetter where
  word n := FreeMonoid.ofList ((List.range' (a n) (a (n+1)-a n)).map
    (fun i => (i, some (replacementLetter r i))))
  nonempty n := by
    have h : 0 < a (n+1) - a n := Nat.sub_pos_of_lt (ha (Nat.lt_succ_self _))
    simp only [FreeMonoid.toList_ofList]
    intro he
    have hlen := congrArg List.length he
    simp [h.ne'] at hlen
  ordered n := by
    simpa only [FreeMonoid.toList_ofList, List.pairwise_map] using List.pairwise_lt_range'
  separated i j hij p hp q hq := by
    obtain ⟨s, hsp, rfl⟩ := List.mem_map.mp hp
    obtain ⟨t, htq, rfl⟩ := List.mem_map.mp hq
    have h₁ := (List.mem_range'_1.mp hsp).2
    have h₂ := (List.mem_range'_1.mp htq).1
    have hEnd : a i + (a (i+1)-a i) = a (i+1) := Nat.add_sub_of_le (ha.monotone (Nat.le_succ _))
    rw [hEnd] at h₁
    exact h₁.trans_le ((ha.monotone (Nat.succ_le_of_lt hij)).trans h₂)

theorem locatedGrouping_valid (r : ℕ → Cantor) (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 0)
    (n : ℕ) : (locatedGrouping r a ha h0).word n ∈ locatedTail finiteCantorAlphabet n := by
  refine ⟨(locatedGrouping r a ha h0).ordered n, ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  refine ⟨(ha.id_le n).trans (List.mem_range'_1.mp hi).1, ?_⟩
  intro z hz
  cases hz
  exact replacementLetter_mem r i

theorem strip_groupedExpansion (X : LocatedWordSequence FiniteCantorLetter)
    (r : ℕ → Cantor) (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 0) :
    stripLocatedWords (X.expand (locatedGrouping r a ha h0)) = regroupWords (wordFilled X r) a ha := by
  funext n
  apply projectionWord_ext
  simp only [stripLocatedWords, LocatedWordSequence.expand, expandLocated_toList, locatedGrouping,
    FreeMonoid.toList_ofList, regroupWords, wordSegment, List.flatMap_map, List.map_flatMap]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro i _
  simp [specializeLocated, fillLocatedWord, wordFilled, List.map_map, Function.comp_def]

theorem locatedWord_rectangle_covered (X : LocatedWordSequence FiniteCantorLetter)
    (hX : IsVariableWordSequence X) (z : Increasing)
    (hz : z ∈ RamseyCone (range (wordEnds (locatedTemplate X)).val)) (r : ℕ → Cantor) :
    ∃ Y : LocatedWordSequence FiniteCantorLetter, LocatedWordReduction finiteCantorAlphabet X Y ∧
      IsConstantWordSequence Y ∧ wordEnds (stripLocatedWords Y) = z ∧
      namesToTags (stripLocatedWords Y) = fun i => (tagsOfVariableWords X hX).embed i (r i) := by
  let W := wordEnds (locatedTemplate X)
  choose t ht using fun n => hz (mem_range_self n)
  have ht : ∀ n, W.val (t n) = z.val n := ht
  have ht' : StrictMono t := by
    intro i j hij
    exact W.property.lt_iff_lt.mp (by rw [ht, ht]; exact z.property hij)
  let a : ℕ → ℕ | 0 => 0 | n + 1 => t n + 1
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => by
    cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ n => exact Nat.succ_lt_succ (ht' (Nat.lt_succ_self _))
  let Z := locatedGrouping r a ha rfl
  let Y := X.expand Z
  have Ystrip := strip_groupedExpansion X r a ha rfl
  refine ⟨Y, ⟨Z, locatedGrouping_valid r a ha rfl, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro n
    apply expandLocated_const
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact Option.some_ne_none _
  · rw [Ystrip]
    apply Subtype.ext
    funext n
    change packedStart (wordLength (regroupWords (wordFilled X r) a ha)) (n+1) = z.val n
    rw [regroupWords_start (wordFilled X r) a ha rfl, wordFilled_length]
    exact ht n
  · rw [Ystrip]
    change namesToTags (regroupWords (wordFilled X r) a ha) = fun i => tagFromTemplate X i (r i)
    rw [← wordFilled_tags X r]
    funext i p
    exact congrArg (fun b : FiniteCantorLetter => b.val i)
      (regroupWords_observation (wordFilled X r) a ha rfl p)

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.RamseyWordRectangle

-- BEGIN RETAINED MODULE ComparisonProof.ParametricTagGrid
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev TagGridAddress (n : ℕ) := Fin n → Bool

def SameTagAddress {n : ℕ} (m : ℕ) (a b : TagGridAddress n) : Prop :=
  ∀ i : Fin n, bitSchedule i.val = m → a i = b i

theorem SameTagAddress.refl {n : ℕ} (m : ℕ) (a : TagGridAddress n) : SameTagAddress m a a :=
  fun _ _ => rfl

theorem SameTagAddress.symm {n m : ℕ} {a b : TagGridAddress n} (h : SameTagAddress m a b) :
    SameTagAddress m b a := fun i hi => (h i hi).symm

theorem SameTagAddress.trans {n m : ℕ} {a b c : TagGridAddress n}
    (h : SameTagAddress m a b) (h' : SameTagAddress m b c) : SameTagAddress m a c :=
  fun i hi => (h i hi).trans (h' i hi)

/-- Pieces of a finite grid of independent Cantor cylinders. Each coordinate
depends only on the splitting choices made at that coordinate. -/
structure TagGrid (n : ℕ) where
  box : TagGridAddress n → TagRectangle
  coherent : ∀ m a b, SameTagAddress m a b → (box a).embed m = (box b).embed m
  separates : ∀ m a b, ¬ SameTagAddress m a b →
    Disjoint (Set.range ((box a).embed m)) (Set.range ((box b).embed m))

def TagGrid.coordinateRefines {n : ℕ} (Q P : TagGrid n) : Prop :=
  ∀ a m, Set.range ((Q.box a).embed m) ⊆ Set.range ((P.box a).embed m)

def TagGrid.start (P : TagRectangle) : TagGrid 0 where
  box _ := P
  coherent _ _ _ _ := rfl
  separates _ _ _ h := (h (fun i => i.elim0)).elim

noncomputable def TagGrid.replace {n : ℕ} (P : TagGrid n) (a : TagGridAddress n) (T : TagRectangle)
    (hT : ∀ m, Set.range (T.embed m) ⊆ Set.range ((P.box a).embed m)) : TagGrid n := by
  classical
  let e (b : TagGridAddress n) (m : ℕ) :=
    if SameTagAddress m a b then T.embed m else (P.box b).embed m
  have proof (b : TagGridAddress n) (m : ℕ) : Topology.IsEmbedding (e b m) := by
    by_cases h : SameTagAddress m a b
    · simpa [e, h] using T.embedding m
    · simpa [e, h] using (P.box b).embedding m
  have sub (b : TagGridAddress n) (m : ℕ) : Set.range (e b m) ⊆ Set.range ((P.box b).embed m) := by
    by_cases h : SameTagAddress m a b
    · simpa [e, h, ← P.coherent m a b h] using hT m
    · simp [e, h]
  refine ⟨fun b => ⟨e b, proof b⟩, ?_, ?_⟩
  · intro m b c h
    have hab : SameTagAddress m a b ↔ SameTagAddress m a c :=
      ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
    by_cases h' : SameTagAddress m a b
    · simp [e, h', hab.mp h']
    · simp [e, h', mt hab.mpr h', P.coherent m b c h]
  · intro m b c h
    exact (P.separates m b c h).mono (sub b m) (sub c m)

theorem TagGrid.replace_refines {n : ℕ} (P : TagGrid n) (a : TagGridAddress n) (T : TagRectangle)
    (hT : ∀ m, Set.range (T.embed m) ⊆ Set.range ((P.box a).embed m)) :
    (P.replace a T hT).coordinateRefines P := by
  classical
  intro b m
  change Set.range (if SameTagAddress m a b then T.embed m else (P.box b).embed m) ⊆ _
  by_cases h : SameTagAddress m a b
  · simpa [h, ← P.coherent m a b h] using hT m
  · simp [h]

theorem TagGrid.replace_box {n : ℕ} (P : TagGrid n) (a : TagGridAddress n) (T : TagRectangle)
    (hT : ∀ m, Set.range (T.embed m) ⊆ Set.range ((P.box a).embed m)) :
    (P.replace a T hT).box a = T := by
  classical
  apply TagRectangle.ext_embed
  funext m
  simp only [TagGrid.replace, if_pos (SameTagAddress.refl m a)]



def previousTagAddress {n : ℕ} (a : TagGridAddress (n + 1)) : TagGridAddress n :=
  fun i => a i.castSucc

noncomputable def patchCantor (f : Cantor → Cantor) (h : Topology.IsEmbedding f)
    (n : ℕ) : Bool → Cantor → Cantor := (splitCantorEmbedding h n).choose

theorem patchCantor_spec (f : Cantor → Cantor) (h : Topology.IsEmbedding f) (n : ℕ) :
    (∀ b, Topology.IsEmbedding (patchCantor f h n b)) ∧
    (∀ b, Set.range (patchCantor f h n b) ⊆ Set.range f) ∧
    Disjoint (Set.range (patchCantor f h n false)) (Set.range (patchCantor f h n true)) ∧
    ∀ b x y i, i < n → patchCantor f h n b x i = patchCantor f h n b y i :=
  (splitCantorEmbedding h n).choose_spec

theorem patchCantor_congr {f g : Cantor → Cantor} (hf : Topology.IsEmbedding f)
    (hg : Topology.IsEmbedding g) (n : ℕ) (eq : f = g) : patchCantor f hf n = patchCantor g hg n := by
  subst g
  rfl

noncomputable def TagGrid.split {n : ℕ} (P : TagGrid n) : TagGrid (n + 1) := by
  classical
  let e (a : TagGridAddress (n + 1)) (m : ℕ) :=
    if m = bitSchedule n then
      patchCantor ((P.box (previousTagAddress a)).embed m) ((P.box (previousTagAddress a)).embedding m) (n + 1)
        (a (Fin.last n))
    else (P.box (previousTagAddress a)).embed m
  have hE (a : TagGridAddress (n + 1)) (m : ℕ) : Topology.IsEmbedding (e a m) := by
    by_cases he : m = bitSchedule n
    · simpa only [e, if_pos he] using (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding m) _).1 _
    · simpa only [e, if_neg he] using (P.box (previousTagAddress a)).embedding m
  have hS (a : TagGridAddress (n + 1)) (m : ℕ) : Set.range (e a m) ⊆
      Set.range ((P.box (previousTagAddress a)).embed m) := by
    by_cases he : m = bitSchedule n
    · simpa only [e, if_pos he] using (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding m) _).2.1 _
    · simp only [e, if_neg he, Set.Subset.rfl]
  refine ⟨fun a => ⟨e a, hE a⟩, ?_, ?_⟩
  · intro m a b h
    have prev : SameTagAddress m (previousTagAddress a) (previousTagAddress b) :=
      fun i hi => h i.castSucc hi
    have same := P.coherent m _ _ prev
    by_cases he : m = bitSchedule n
    · have last := h (Fin.last n) he.symm
      simp only [e, if_pos he, last]
      exact congrFun (patchCantor_congr _ _ _ same) (b (Fin.last n))
    · simpa only [e, if_neg he] using same
  · intro m a b h
    by_cases prev : SameTagAddress m (previousTagAddress a) (previousTagAddress b)
    · have mismatch : bitSchedule n = m ∧ a (Fin.last n) ≠ b (Fin.last n) := by
        by_contra! hc
        apply h
        intro i hi
        induction i using Fin.lastCases with
        | last => exact hc hi
        | cast i => exact prev i hi
      have same := P.coherent m _ _ prev
      have samePatch : patchCantor ((P.box (previousTagAddress a)).embed m)
          ((P.box (previousTagAddress a)).embedding m) (n + 1) =
          patchCantor ((P.box (previousTagAddress b)).embed m)
            ((P.box (previousTagAddress b)).embedding m) (n + 1) := patchCantor_congr _ _ _ same
      have spec := (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding m) (n + 1)).2.2.1
      simp only [e, if_pos mismatch.1.symm, ← samePatch]
      cases ha : a (Fin.last n) <;> cases hb : b (Fin.last n) <;> simp_all [disjoint_comm]
    · exact (P.separates m _ _ prev).mono (hS a m) (hS b m)

theorem TagGrid.split_refines {n : ℕ} (P : TagGrid n) (a : TagGridAddress (n + 1)) (m : ℕ) :
    Set.range ((P.split.box a).embed m) ⊆ Set.range ((P.box (previousTagAddress a)).embed m) := by
  classical
  by_cases e : m = bitSchedule n
  · simpa only [TagGrid.split, if_pos e] using
      (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding m) _).2.1 (a (Fin.last n))
  · simp only [TagGrid.split, if_neg e, Set.Subset.rfl]

theorem TagGrid.split_decides {n : ℕ} (P : TagGrid n) (a : TagGridAddress (n + 1))
    {x y : Cantor} (hx : x ∈ Set.range ((P.split.box a).embed (bitSchedule n)))
    (hy : y ∈ Set.range ((P.split.box a).embed (bitSchedule n))) (i : ℕ) (hi : i < n + 1) : x i = y i := by
  classical
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  simpa only [TagGrid.split, if_pos rfl] using
    (patchCantor_spec _ ((P.box (previousTagAddress a)).embedding (bitSchedule n)) (n + 1)).2.2.2
      (a (Fin.last n)) x y i hi

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricTagGrid

-- BEGIN RETAINED MODULE ComparisonProof.ParametricTagLimit
section


set_option autoImplicit false
open Set Filter Topology

namespace HypersmoothCounterexamples.Comparisons

def tagAddress {n : ℕ} (r : ℕ → Cantor) : TagGridAddress n :=
  fun i => r (bitSchedule i.val) (Nat.unpair i.val).2

def oneTagAddress {n : ℕ} (r : Cantor) : TagGridAddress n := fun i => r (Nat.unpair i.val).2

theorem tagGrid_limit (S : (n : ℕ) → TagGrid n)
    (step : ∀ n, (S (n + 1)).coordinateRefines (S n).split) :
    ∃ P : TagRectangle, ∀ (r : ℕ → Cantor) n m,
      P.embed m (r m) ∈ Set.range (((S n).box (tagAddress r)).embed m) := by
  classical
  let V (m : ℕ) (r : Cantor) (n : ℕ) := Set.range (((S n).box (oneTagAddress r)).embed m)
  have nonempty (m : ℕ) (r : Cantor) (n : ℕ) : (V m r n).Nonempty := Set.range_nonempty _
  have compact (m : ℕ) (r : Cantor) (n : ℕ) : IsCompact (V m r n) :=
    ((S n).box (oneTagAddress r)).compactCoordinate m
  have nested (m : ℕ) (r : Cantor) (n : ℕ) : V m r (n + 1) ⊆ V m r n :=
    (step n _ m).trans ((S n).split_refines _ m)
  have available (m : ℕ) (r : Cantor) : ∃ v : Cantor, ∀ n, v ∈ V m r n := by
    have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (V m r)
      (nested m r) (nonempty m r) (compact m r 0) (fun n => (compact m r n).isClosed)
    simpa only [nonempty_def, mem_iInter] using h
  choose e mem using available
  have cont (m : ℕ) : Continuous (e m) := by
    apply continuous_pi
    intro k
    obtain ⟨n, hn, hs⟩ := bitSchedule_unbounded m k
    apply continuous_iff_continuousAt.mpr
    intro r
    have finiteClose (i : ℕ) : ∀ᶠ t in nhds r, t i = r i :=
      (continuous_apply i).continuousAt (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))
    have allClose : ∀ᶠ t in nhds r, ∀ i < n + 1, t i = r i :=
      (Filter.eventually_all_finite (finite_lt_nat (n + 1))).mpr (fun i _ => finiteClose i)
    have eq : ∀ᶠ t in nhds r, e m t k = e m r k := allClose.mono fun t ht => by
      have addr : oneTagAddress (n := n + 1) t = oneTagAddress r := by
        funext i
        exact ht _ ((Nat.unpair_right_le i.val).trans_lt i.isLt)
      let a := oneTagAddress (n := n + 1) r
      have left : e m t ∈ Set.range (((S (n+1)).box a).embed m) := by
        simpa only [V, addr] using mem m t (n + 1)
      have left' : e m t ∈ Set.range ((((S n).split).box a).embed (bitSchedule n)) := by
        rw [hs]
        exact step n a m left
      have right' : e m r ∈ Set.range ((((S n).split).box a).embed (bitSchedule n)) := by
        rw [hs]
        exact step n a m (mem m r (n + 1))
      exact (S n).split_decides a left' right' k (Nat.lt_succ_of_le hn)
    exact continuousAt_const.congr (eq.mono fun _ he => he.symm)
  have inj (m : ℕ) : Function.Injective (e m) := by
    intro r t h
    funext j
    by_contra he
    let n := Nat.pair m j
    have neq : ¬ SameTagAddress m (oneTagAddress (n := n + 1) r) (oneTagAddress t) := by
      intro hh
      apply he
      simpa [bitSchedule, oneTagAddress, n] using hh (Fin.last n) (by simp [bitSchedule, n])
    exact Set.disjoint_left.mp ((S (n + 1)).separates _ _ _ neq) (mem m r _) (h ▸ mem m t _)
  let P : TagRectangle := ⟨e, fun m => ((cont m).isClosedEmbedding (inj m)).isEmbedding⟩
  refine ⟨P, fun r n m => ?_⟩
  have eAddr : SameTagAddress m (oneTagAddress (r m)) (tagAddress (n := n) r) := by
    intro i hi
    simp only [oneTagAddress, tagAddress, hi]
  rw [← (S n).coherent m _ _ eAddr]
  exact mem m (r m) n

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricTagLimit

-- BEGIN RETAINED MODULE ComparisonProof.ParametricFiniteThinning
section


set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

def TagRectangle.refines (Q P : TagRectangle) : Prop :=
  ∀ m, Set.range (Q.embed m) ⊆ Set.range (P.embed m)

theorem TagRectangle.refines_carrier {P Q : TagRectangle} (h : Q.refines P) : Q.carrier ⊆ P.carrier :=
  fun _ hq m => h m (hq m)

def ProductRamseyDecision (C : Set (Increasing × (ℕ → Cantor)))
    (s : Finset ℕ) (L : Set ℕ) (P : TagRectangle) : Prop :=
  ramseyNeighborhood s L ×ˢ P.carrier ⊆ C ∨ ramseyNeighborhood s L ×ˢ P.carrier ⊆ Cᶜ

theorem ProductRamseyDecision.mono {C : Set (Increasing × (ℕ → Cantor))} {s : Finset ℕ}
    {L M : Set ℕ} {P Q : TagRectangle} (h : ProductRamseyDecision C s L P)
    (hL : M ⊆ L) (hP : Q.refines P) : ProductRamseyDecision C s M Q := by
  have sub : ramseyNeighborhood s M ×ˢ Q.carrier ⊆ ramseyNeighborhood s L ×ˢ P.carrier :=
    Set.prod_mono (ramseyNeighborhood_mono s hL) (TagRectangle.refines_carrier hP)
  exact h.imp (fun he => sub.trans he) (fun he => sub.trans he)

def ParametricHomogeneity : Prop :=
  ∀ (C : Set (Increasing × (ℕ → Cantor))), MeasurableSet C →
  ∀ (s : Finset ℕ) (L : Set ℕ), L.Infinite → Above s L → ∀ P : TagRectangle,
    ∃ (M : Set ℕ) (Q : TagRectangle), M ⊆ L ∧ M.Infinite ∧ Q.refines P ∧ ProductRamseyDecision C s M Q

theorem finiteProductRamseyDecisions {n : ℕ} {C : Set (Increasing × (ℕ → Cantor))}
    (regular : ParametricHomogeneity) (hC : MeasurableSet C) (P : TagGrid n)
    (L : Set ℕ) (hL : L.Infinite) (tasks : Finset (Finset ℕ × TagGridAddress n))
    (hTasks : ∀ s ∈ tasks, Above s.1 L) :
    ∃ (M : Set ℕ) (Q : TagGrid n), M ⊆ L ∧ M.Infinite ∧ Q.coordinateRefines P ∧
      ∀ p ∈ tasks, ProductRamseyDecision C p.1 M (Q.box p.2) := by
  classical
  induction tasks using Finset.induction_on generalizing P L with
  | empty => exact ⟨L, P, subset_rfl, hL, fun _ _ => subset_rfl, by simp⟩
  | @insert p tasks hp ih =>
    obtain ⟨M, Q, hML, hM, hQP, hQ⟩ := ih P L hL (fun s hs => hTasks s (Finset.mem_insert_of_mem hs))
    obtain ⟨R, T, hRM, hR, hT, hResult⟩ := regular C hC p.1 M hM
      ((hTasks p (Finset.mem_insert_self _ _)).mono hML) (Q.box p.2)
    let S := Q.replace p.2 T hT
    have hSQ : S.coordinateRefines Q := Q.replace_refines p.2 T hT
    refine ⟨R, S, hRM.trans hML, hR, fun a m => (hSQ a m).trans (hQP a m), ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with e | he
    · subst a
      simpa only [S, Q.replace_box p.2 T hT] using hResult
    · exact (hQ a he).mono hRM (hSQ a.2)

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricFiniteThinning

-- BEGIN RETAINED MODULE ComparisonProof.ParametricRelative
section



set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

theorem increasing_range_injective : Function.Injective (fun x : Increasing => range x.val) := by
  intro x y hxy
  change range x.val = range y.val at hxy
  apply Subtype.ext
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy (x.val n) (y.val n) with h | h | h
    · have hmem : x.val n ∈ range y.val := hxy ▸ mem_range_self n
      obtain ⟨m, he⟩ := hmem
      have hm : m < n := y.property.lt_iff_lt.mp (he ▸ h)
      have hn := x.property.injective ((ih m hm).trans he)
      omega
    · exact h
    · have hmem : y.val n ∈ range x.val := hxy.symm ▸ mem_range_self n
      obtain ⟨m, he⟩ := hmem
      have hm : m < n := x.property.lt_iff_lt.mp (he ▸ h)
      have hn := y.property.injective ((ih m hm).symm.trans he)
      omega

/-- Reindex the reservoir and adjoin the prescribed finite initial segment. -/
noncomputable def liftRamseyStem (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hAbove : Above s L)
    (x : Increasing) : Increasing := by
  classical
  let tail := enumerateIncreasing L hL
  refine ⟨fun n => if h : n < s.card then rankLetter s ⟨n,h⟩ else tail.val (x.val (n-s.card)), ?_⟩
  intro i j hij
  by_cases hj : j < s.card
  · simp only [dif_pos hj, dif_pos (hij.trans hj)]
    exact rankLetter_strictMono s hij
  · by_cases hi : i < s.card
    · simp only [dif_pos hi, dif_neg hj]
      apply hAbove _ (rankLetter_mem _ _)
      rw [← range_enumerateIncreasing L hL]
      exact mem_range_self _
    · simp only [dif_neg hi, dif_neg hj]
      exact tail.property (x.property (by omega))

theorem liftRamseyStem_continuous (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hAbove : Above s L) :
    Continuous (liftRamseyStem s L hL hAbove) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  by_cases he : n < s.card
  · simpa only [liftRamseyStem, dif_pos he] using
      (continuous_const : Continuous (fun _ : Increasing => rankLetter s ⟨n, he⟩))
  · simp only [liftRamseyStem, dif_neg he]
    exact continuous_of_discreteTopology.comp ((continuous_apply (n-s.card)).comp continuous_subtype_val)

theorem liftRamseyStem_range (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hAbove : Above s L)
    (x : Increasing) : range (liftRamseyStem s L hL hAbove x).val =
      (s : Set ℕ) ∪ (enumerateIncreasing L hL).val '' range x.val := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    by_cases hn : n < s.card
    · exact Or.inl (by simpa only [liftRamseyStem, dif_pos hn] using rankLetter_mem s ⟨n, hn⟩)
    · exact Or.inr ⟨x.val (n-s.card), mem_range_self _, by simp [liftRamseyStem, hn]⟩
  · intro hz
    rcases hz with hz | ⟨_, ⟨n, rfl⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := rankLetter_surjOn s hz
      exact ⟨i.val, by simp [liftRamseyStem, i.isLt]⟩
    · exact ⟨s.card + n, by simp [liftRamseyStem]⟩

theorem liftRamseyStem_surj (s : Finset ℕ) {L M : Set ℕ} (hL : L.Infinite) (hAbove : Above s L)
    {y : Increasing} (hy : y ∈ ramseyNeighborhood s ((enumerateIncreasing L hL).val '' M)) :
    ∃ x ∈ RamseyCone M, liftRamseyStem s L hL hAbove x = y := by
  let g := (enumerateIncreasing L hL).val
  let R := M ∩ g ⁻¹' range y.val
  have dis : ∀ n, g n ∉ (s : Set ℕ) := by
    intro n hn
    have hmem : g n ∈ L := by
      rw [← range_enumerateIncreasing L hL]
      exact mem_range_self _
    exact (lt_irrefl _ (hAbove _ hn _ hmem))
  have image : g '' R = range y.val \ (s : Set ℕ) := by
    ext z
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hm.2, dis m⟩
    · rintro ⟨hz, hs⟩
      rcases hy.2 hz with hm | ⟨m, hm, rfl⟩
      · contradiction
      · exact ⟨m, ⟨hm,hz⟩, rfl⟩
  have inf : R.Infinite := by
    intro hf
    have hi := (infinite_range_increasing y).diff s.finite_toSet
    rw [← image] at hi
    exact hi (hf.image g)
  let x := enumerateIncreasing R inf
  refine ⟨x, ?_, increasing_range_injective ?_⟩
  · change range x.val ⊆ M
    rw [range_enumerateIncreasing]
    exact inter_subset_left
  · change range (liftRamseyStem s L hL hAbove x).val = range y.val
    rw [liftRamseyStem_range, range_enumerateIncreasing, ← show g = (enumerateIncreasing L hL).val from rfl, image]
    apply Subset.antisymm
    · exact union_subset hy.1 diff_subset
    · intro z hz
      by_cases hzs : z ∈ (s : Set ℕ)
      · exact Or.inl hzs
      · exact Or.inr ⟨hz, hzs⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricRelative

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordCuts
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def LocatedWordSequence.drop {A : Type*} (x : LocatedWordSequence A) (d : ℕ) : LocatedWordSequence A :=
  ⟨fun n => x.word (d+n),fun _ => x.nonempty _,fun _ => x.ordered _,
    fun _ _ h => x.separated _ _ (Nat.add_lt_add_left h _)⟩

def locatedIdentity {A : Type*} : LocatedWordSequence A where
  word n := FreeMonoid.of (n,none)
  nonempty _ := by simp
  ordered _ := by simp
  separated i j h := by
    intro p hp q hq
    have hp' : p = (i,none) := by simpa using hp
    have hq' : q = (j,none) := by simpa using hq
    simpa [hp',hq'] using h

theorem locatedIdentity_valid {A : Type*} (L : ℕ → Finset A) (n : ℕ) :
    (locatedIdentity (A := A)).word n ∈ locatedTail L n := by
  simp [locatedIdentity,locatedTail]

theorem expandLocated_identityWord {A : Type*} (x : ℕ → LocatedWord A) (n : ℕ) :
    expandLocated x (locatedIdentity.word n) = x n := by
  simp [locatedIdentity,expandLocated,specializeLocated]

theorem LocatedWordReduction.refl {A : Type*} (L : ℕ → Finset A) (x : LocatedWordSequence A) :
    LocatedWordReduction L x x :=
  ⟨locatedIdentity,locatedIdentity_valid L,expandLocated_identityWord x.word⟩

def shiftLocatedWord {A : Type*} (n : ℕ) : LocatedWord A →* LocatedWord A :=
  FreeMonoid.map (fun p => (n+p.1,p.2))

theorem shiftLocatedWord_toList {A : Type*} (n : ℕ) (w : LocatedWord A) :
    (shiftLocatedWord n w).toList = w.toList.map (fun p => (n+p.1,p.2)) := rfl

theorem shiftLocatedWord_valid {A : Type*} (L : ℕ → Finset A) (d n : ℕ)
    {w : LocatedWord A} (hw : w ∈ locatedTail (fun i => L (d+i)) n) :
    shiftLocatedWord d w ∈ locatedTail L (d+n) := by
  refine ⟨?_,fun p hp => ?_⟩
  · rw [shiftLocatedWord_toList,List.pairwise_map]
    exact hw.1.imp (fun h => Nat.add_lt_add_left h _)
  · rw [shiftLocatedWord_toList,List.mem_map] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨Nat.add_le_add_left (hw.2 q hq).1 _,(hw.2 q hq).2⟩

theorem expandLocated_shift {A : Type*} (x : LocatedWordSequence A) (d : ℕ)
    (w : LocatedWord A) :
    expandLocated x.word (shiftLocatedWord d w) = expandLocated (x.drop d).word w := by
  have hx : (expandLocated x.word).comp (shiftLocatedWord d) = expandLocated (x.drop d).word := by
    apply FreeMonoid.hom_eq
    intro p
    simp [expandLocated,shiftLocatedWord,LocatedWordSequence.drop]
  exact congrFun (congrArg DFunLike.coe hx) w

def precutWord {A : Type*} (d : ℕ) (z : LocatedWordSequence A) (n : ℕ) : LocatedWord A :=
  if n<d then locatedIdentity.word n else shiftLocatedWord d (z.word (n-d))

def precutSequence {A : Type*} (d : ℕ) (z : LocatedWordSequence A) :
    LocatedWordSequence A where
  word := precutWord d z
  nonempty n := by
    by_cases hn : n<d
    · simpa [precutWord,hn] using (locatedIdentity (A := A)).nonempty n
    · simpa [precutWord,hn,shiftLocatedWord_toList] using z.nonempty (n-d)
  ordered n := by
    by_cases hn : n<d
    · simpa [precutWord,hn] using (locatedIdentity (A := A)).ordered n
    · simp only [precutWord,if_neg hn,shiftLocatedWord_toList,List.pairwise_map]
      exact (z.ordered (n-d)).imp (fun h => Nat.add_lt_add_left h _)
  separated i j hij := by
    intro p hp q hq
    by_cases hj : j<d
    · have hi := hij.trans hj
      exact (locatedIdentity (A := A)).separated _ _ hij p
        (by simpa [precutWord,hi] using hp) q (by simpa [precutWord,hj] using hq)
    · simp only [precutWord,if_neg hj,shiftLocatedWord_toList,List.mem_map] at hq
      obtain ⟨q',hq',rfl⟩ := hq
      by_cases hi : i<d
      · have hp' : p = (i,none) := by simpa [precutWord,hi,locatedIdentity] using hp
        subst p
        exact hi.trans_le (Nat.le_add_right _ _)
      · simp only [precutWord,if_neg hi,shiftLocatedWord_toList,List.mem_map] at hp
        obtain ⟨p',hp',rfl⟩ := hp
        exact Nat.add_lt_add_left (z.separated _ _ (by omega) p' hp' q' hq') _

theorem precutSequence_valid {A : Type*} (L : ℕ → Finset A)
    (d : ℕ) {z : LocatedWordSequence A} (hz : ∀ n, z.word n ∈ locatedTail (fun i => L (d+i)) n) :
    ∀ n, (precutSequence d z).word n ∈ locatedTail L n := by
  intro n
  by_cases hn : n<d
  · simpa [precutSequence,precutWord,hn] using locatedIdentity_valid L n
  · have he : d+(n-d)=n := by omega
    simpa [precutSequence,precutWord,hn,he] using shiftLocatedWord_valid L d _ (hz (n-d))

theorem precutSequence_eq_before {A : Type*} (x z : LocatedWordSequence A)
    (d n : ℕ) (hn : n<d) :
    (x.expand (precutSequence d z)).word n = x.word n := by
  change expandLocated x.word (precutWord d z n) = _
  simp [precutWord,hn,expandLocated_identityWord]

theorem precutSequence_eq_drop {A : Type*} (x z : LocatedWordSequence A) (d n : ℕ) :
    (x.expand (precutSequence d z)).word (d+n) = ((x.drop d).expand z).word n := by
  change expandLocated x.word (precutWord d z (d+n)) =
    expandLocated (x.drop d).word (z.word n)
  simp [precutWord,show ¬d+n<d by omega,expandLocated_shift]

theorem precutSequence_reduction {A : Type*} (L : ℕ → Finset A)
    (x : LocatedWordSequence A) (d : ℕ) {z : LocatedWordSequence A}
    (hz : ∀ n, z.word n ∈ locatedTail (fun i => L (d+i)) n) :
    LocatedWordReduction L x (x.expand (precutSequence d z)) :=
  ⟨precutSequence d z,precutSequence_valid L d hz,fun _ => rfl⟩

theorem precutSequence_variable {A : Type*} {x : LocatedWordSequence A} (hx : IsVariableWordSequence x)
    (d : ℕ) {z : LocatedWordSequence A} (hz : IsVariableWordSequence ((x.drop d).expand z)) :
    IsVariableWordSequence (x.expand (precutSequence d z)) := by
  intro n
  by_cases hn : n<d
  · rw [precutSequence_eq_before x z d n hn]
    exact hx n
  · have h : n = d+(n-d) := by omega
    rw [h,precutSequence_eq_drop]
    exact hz _

theorem tail_span_shift {A : Type*} (L : ℕ → Finset A) (x : LocatedWordSequence A)
    (d : ℕ) {w : LocatedWord A} :
    w ∈ locatedFiniteSpan L x.word d →
    w ∈ locatedFiniteSpan (fun i => L (d+i)) (x.drop d).word 0 := by
  rintro ⟨s,hs,hOrder,hValid,rfl⟩
  let r := s.map (fun p => (p.1-d,p.2))
  refine ⟨r,by simpa [r] using hs,?_,?_,?_⟩
  · unfold r
    rw [List.pairwise_map]
    rw [List.pairwise_iff_getElem] at hOrder ⊢
    intro i j hi hj hij
    have hd := (hValid s[i] (List.getElem_mem hi)).1
    have := hOrder i j hi hj hij
    omega
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have he : d+(q.1-d)=q.1 := by have := (hValid q hq).1; omega
    exact ⟨Nat.zero_le _,by simpa only [he] using (hValid q hq).2⟩
  · simp only [r,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    have he : d+(p.1-d)=p.1 := by have := (hValid p hp).1; omega
    simp [LocatedWordSequence.drop,he]

theorem exists_homogeneous_preserving_word_cut {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a ∈ L n)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) (d : ℕ) (q : LocatedWord A → Bool) :
    ∃ (y : LocatedWordSequence A) (b : Bool), LocatedWordReduction L x y ∧
      IsVariableWordSequence y ∧ (∀ n<d, y.word n=x.word n) ∧
      ∀ w ∈ locatedFiniteSpan L y.word d, q w=b := by
  let L' (n : ℕ) := L (d+n)
  have hL' : Monotone L' := fun i j h => hL (Nat.add_le_add_left h _)
  have hAll' (a : A) : ∃ n, a∈L' n := by
    obtain ⟨n,hn⟩ := hAll a
    exact ⟨n,hL (Nat.le_add_left _ _) hn⟩
  obtain ⟨z,b,hz,hVariable,hSpan⟩ := exists_homogeneous_locatedReduction L' hL' hAll' (x.drop d)
    (fun n => hx (d+n)) 0 q
  have hValid (n : ℕ) : z.word n ∈ locatedTail L' n := by simpa using hz n
  let y := x.expand (precutSequence d z)
  refine ⟨y,b,precutSequence_reduction L x d hValid,precutSequence_variable hx d hVariable,
    fun n hn => precutSequence_eq_before x z d n hn,fun w hw => ?_⟩
  have hh := tail_span_shift L y d hw
  have he : (y.drop d).word = ((x.drop d).expand z).word :=
    funext (precutSequence_eq_drop x z d)
  rw [he] at hh
  exact hSpan w hh

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordCuts

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordSupport
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def locatedUses {A : Type*} (x : LocatedWordSequence A) (w : LocatedWord A) (n : ℕ) : Prop :=
  ∃ p ∈ w.toList, ∃ q ∈ (x.word n).toList, p.1=q.1

theorem locatedUses_expand_iff {A : Type*} (x : LocatedWordSequence A) (w : LocatedWord A) (n : ℕ) :
    locatedUses x (expandLocated x.word w) n ↔ ∃ p ∈ w.toList, p.1=n := by
  constructor
  · rintro ⟨p,hp,q,hq,he⟩
    rw [expandLocated_toList,List.mem_flatMap] at hp
    obtain ⟨t,ht,htp⟩ := hp
    obtain ⟨p',hp',hpos⟩ := specializeLocated_position t.2 htp
    refine ⟨t,ht,?_⟩
    rcases lt_trichotomy t.1 n with h | h | h
    · have hlt := x.separated _ _ h p' hp' q hq
      omega
    · exact h
    · have hlt := x.separated _ _ h q hq p' hp'
      omega
  · rintro ⟨p,hp,he⟩
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (specializeLocated_nonempty p.2 (x.nonempty p.1))
    obtain ⟨q',hq',he'⟩ := specializeLocated_position p.2 hq
    refine ⟨q,?_,q',he ▸ hq',he'⟩
    rw [expandLocated_toList,List.mem_flatMap]
    exact ⟨p,hp,hq⟩

theorem locatedUses_reduct_iff {A : Type*}
    (x y z : LocatedWordSequence A) (hEq : ∀ n, expandLocated x.word (z.word n) = y.word n)
    (n i : ℕ) :
    locatedUses x (y.word n) i ↔ ∃ p ∈ (z.word n).toList, p.1=i := by
  rw [← hEq n,locatedUses_expand_iff]

theorem supports_of_reduct_before {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (h : LocatedWordReduction L x y) {n m i j : ℕ} (hnm : n<m)
    (hi : locatedUses x (y.word n) i) (hj : locatedUses x (y.word m) j) :
    i<j := by
  obtain ⟨z,_,hz⟩ := h
  obtain ⟨p,hp,rfl⟩ := (locatedUses_reduct_iff x y z hz n i).mp hi
  obtain ⟨q,hq,rfl⟩ := (locatedUses_reduct_iff x y z hz m j).mp hj
  exact z.separated _ _ hnm _ hp _ hq

theorem locatedUses_has_index {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (h : LocatedWordReduction L x y) (n : ℕ) :
    ∃ i : ℕ, n ≤ i ∧ locatedUses x (y.word n) i := by
  obtain ⟨z,hz,hEq⟩ := h
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (z.nonempty n)
  exact ⟨p.1,((hz n).2 p hp).1,(locatedUses_reduct_iff x y z hEq n p.1).mpr ⟨p,hp,rfl⟩⟩

theorem locatedUses_finite {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (h : LocatedWordReduction L x y) (n : ℕ) :
    {i | locatedUses x (y.word n) i}.Finite := by
  obtain ⟨z,_,hEq⟩ := h
  apply (Set.finite_Iio (wordSupportBound (z.word n))).subset
  intro i hi
  obtain ⟨p,hp,rfl⟩ := (locatedUses_reduct_iff x y z hEq n i).mp hi
  exact lt_wordSupportBound hp

theorem constantBlockChoices {A : Type*} (x : LocatedWordSequence A)
    (hx : IsVariableWordSequence x) {w : LocatedWord A}
    (hc : expandLocated x.word w ∈ locatedConstant) :
    w ∈ locatedConstant := by
  intro p hp hz
  obtain ⟨q,hq,hqz⟩ := hx p.1
  apply hc q _ hqz
  rw [expandLocated_toList,List.mem_flatMap]
  exact ⟨p,hp,by simpa [specializeLocated,hz] using hq⟩

theorem locatedFiniteSpan_of_expansion {A : Type*} {L : ℕ → Finset A}
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) (w : LocatedWord A) {n : ℕ}
    (hw : w ∈ locatedTail L n) (hn : w.toList ≠ [])
    (hc : expandLocated x.word w ∈ locatedConstant) :
    expandLocated x.word w ∈ locatedFiniteSpan L x.word n := by
  classical
  have hW := constantBlockChoices x hx hc
  let read (p : ℕ × Option A) := (p.1,p.2.getD (Classical.choice (show Nonempty A from by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hn
    cases ho : t.2 with
    | none => exact (hW t ht ho).elim
    | some a => exact ⟨a⟩)))
  let s := w.toList.map read
  refine ⟨s,by simpa [s] using hn,?_,?_,?_⟩
  · rw [List.pairwise_map]
    exact hw.1
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    refine ⟨(hw.2 r hr).1,?_⟩
    cases hSome : r.2 with
    | none => exact (hW r hr hSome).elim
    | some a => simpa [read,hSome] using (hw.2 r hr).2 a hSome
  · change FreeMonoid.lift (fun q : ℕ × Option A => specializeLocated q.2 (x.word q.1)) w = _
    rw [← FreeMonoid.ofList_toList w,FreeMonoid.lift_ofList]
    simp only [s,List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    cases hp' : p.2 with
    | none => exact (hW p hp hp').elim
    | some a =>
      simp [expandLocated,FreeMonoid.lift_eval_of,specializeLocated,read,hp']

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordSupport

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordFusion
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem expandLocated_saturates {A : Type*} (x : LocatedWordSequence A) {u : LocatedWord A}
    {p q : ℕ × Option A} (hp : p ∈ u.toList) (hq : q ∈ (x.word p.1).toList) :
    ∃ r ∈ (expandLocated x.word u).toList, r.1=q.1 := by
  have he : q.1 ∈ (specializeLocated p.2 (x.word p.1)).toList.map Prod.fst := by
    rw [specializeLocated_positions]
    exact List.mem_map.mpr ⟨q,hq,rfl⟩
  obtain ⟨r,hr,hrq⟩ := List.mem_map.mp he
  refine ⟨r,?_,hrq⟩
  rw [expandLocated_toList,List.mem_flatMap]
  exact ⟨p,hp,hr⟩

theorem expandLocated_before_inv {A : Type*} (x : LocatedWordSequence A) {u v : LocatedWord A}
    (h : locatedWordBefore (expandLocated x.word u) (expandLocated x.word v)) :
    locatedWordBefore u v := by
  intro p hp q hq
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (x.nonempty p.1)
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact hlt
  · have hA : a ∈ (x.word q.1).toList := heq ▸ ha
    obtain ⟨r,hr,hrA⟩ := expandLocated_saturates x hp ha
    obtain ⟨s,hs,hsA⟩ := expandLocated_saturates x hq hA
    have hlt := h r hr s hs
    omega
  · obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (x.nonempty q.1)
    obtain ⟨r,hr,hrA⟩ := expandLocated_saturates x hp ha
    obtain ⟨s,hs,hsB⟩ := expandLocated_saturates x hq hb
    have hlt := h r hr s hs
    have hgt' := x.separated _ _ hgt b hb a ha
    omega

theorem wordSequence_of_pointwise_reductions {A : Type*} {L : ℕ → Finset A}
    {x y : LocatedWordSequence A}
    (h : ∀ n, ∃ w, w ∈ locatedTail L n ∧ w.toList ≠ [] ∧ expandLocated x.word w = y.word n) :
    LocatedWordReduction L x y := by
  classical
  choose w hw hn he using h
  let z : LocatedWordSequence A :=
    ⟨w,hn,fun n => (hw n).1,fun i j hij => by
      apply expandLocated_before_inv x
      simpa only [he] using y.separated i j hij⟩
  exact ⟨z,hw,he⟩

theorem wordSequence_prefix_stable {A : Type*} (X : ℕ → LocatedWordSequence A)
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n) {a b n : ℕ}
    (hab : a≤b) (hn : n<a) : (X b).word n=(X a).word n := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => exact (hStay b n (hn.trans_le hb)).trans ih

def wordFusionLimit {A : Type*} (X : ℕ → LocatedWordSequence A)
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n) :
    LocatedWordSequence A where
  word n := (X (n+1)).word n
  nonempty n := (X (n+1)).nonempty n
  ordered n := (X (n+1)).ordered n
  separated i j hij := by
    have hi : (X (j+1)).word i = (X (i+1)).word i :=
      wordSequence_prefix_stable X hStay (Nat.succ_le_succ hij.le) (Nat.lt_succ_self i)
    simpa only [hi] using (X (j+1)).separated i j hij

theorem wordFusionLimit_preserves {A : Type*} (X : ℕ → LocatedWordSequence A)
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n) (i n : ℕ) (hn : n < i) :
    (wordFusionLimit X hStay).word n = (X i).word n :=
  (wordSequence_prefix_stable X hStay (Nat.succ_le_of_lt hn) (Nat.lt_succ_self n)).symm

theorem wordFusionLimit_reduces {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (X : ℕ → LocatedWordSequence A)
    (hStep : ∀ i, LocatedWordReduction L (X i) (X (i+1)))
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n) (i : ℕ) :
    LocatedWordReduction L (X i) (wordFusionLimit X hStay) := by
  have hChain (j : ℕ) (hij : i≤j) : LocatedWordReduction L (X i) (X j) := by
    induction j, hij using Nat.le_induction with
    | base => exact LocatedWordReduction.refl L (X i)
    | succ j _ ih => exact LocatedWordReduction.trans hL ih (hStep j)
  apply wordSequence_of_pointwise_reductions
  intro n
  let j := max i (n+1)
  have he : (X j).word n = (wordFusionLimit X hStay).word n :=
    wordSequence_prefix_stable X hStay (le_max_right _ _) (Nat.lt_succ_self n)
  obtain ⟨z,hz,hz'⟩ := hChain j (le_max_left _ _)
  exact ⟨z.word n,hz n,z.nonempty n,(hz' n).trans he⟩

theorem wordFusionLimit_variable {A : Type*} (X : ℕ → LocatedWordSequence A)
    (hStay : ∀ i n : ℕ, n < i → (X (i+1)).word n = (X i).word n)
    (hX : ∀ i, IsVariableWordSequence (X i)) :
    IsVariableWordSequence (wordFusionLimit X hStay) :=
  fun n => hX (n+1) n

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordFusion

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordStems
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def WordStemTemplates {A : Type*} (L : ℕ → Finset A) (d : ℕ) (raw : List (LocatedWord A)) : Prop :=
  raw.Pairwise locatedWordBefore ∧
    ∀ w ∈ raw, w.toList ≠ [] ∧ w ∈ locatedConstant ∧ w ∈ locatedTail L 0 ∧
      ∀ p ∈ w.toList, p.1 < d

def wordStems {A : Type*} (L : ℕ → Finset A) (x : LocatedWordSequence A) (d : ℕ) :
    Set (List (LocatedWord A)) :=
  (List.map (expandLocated x.word)) '' {raw | WordStemTemplates L d raw}

theorem finite_lists_of_finite {A : Type*} {S : Set A} (hS : S.Finite) (d : ℕ) :
    {l : List A | l.length≤d ∧ ∀ x ∈ l, x∈S}.Finite := by
  classical
  letI : Finite S := hS.to_subtype
  let c (p : Σ i : Fin (d+1), Fin i.val → S) := List.ofFn p.2
  have hFinite : {l : List S | l.length ≤ d}.Finite := (finite_range c).subset <| by
    intro l hl
    exact ⟨⟨⟨l.length,Nat.lt_succ_of_le hl⟩,l.get⟩,List.ofFn_get l⟩
  refine (hFinite.image (List.map Subtype.val)).subset ?_
  intro l hl
  have read (p : List A) (hp : ∀ a∈p, a∈S) :
      ∃ r : List S, r.length=p.length ∧ r.map Subtype.val = p := by
    induction p with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons a p ih =>
      obtain ⟨r,hr,he⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
      exact ⟨⟨a,hp a List.mem_cons_self⟩ :: r,by simp [hr],by simp [he]⟩
  obtain ⟨r,hr,he⟩ := read l hl.2
  exact ⟨r,hr.trans_le hl.1,he⟩

theorem list_length_le_of_bounded_indices {A : Type*} {l : List A} (g : A → ℕ)
    (h : l.Pairwise (fun p q => g p < g q)) {d : ℕ} (hb : ∀ a ∈ l, g a<d) :
    l.length≤d := by
  have hPair : (l.map g).Pairwise (·<·) := List.pairwise_map.mpr h
  have hNo : (l.map g).Nodup := hPair.imp (fun h => ne_of_lt h)
  have hsub : (l.map g).toFinset ⊆ Finset.range d := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact Finset.mem_range.mpr (hb p hp)
  have hCard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hNo,List.length_map,Finset.card_range] at hCard
  exact hCard

def locatedHeadIndex {A : Type*} (w : LocatedWord A) : ℕ :=
  ((w.toList.head?).map Prod.fst).getD 0

theorem locatedHeadIndex_some {A : Type*} (w : LocatedWord A) (hw : w.toList ≠ []) :
    ∃ p ∈ w.toList, p.1 = locatedHeadIndex w := by
  cases he : w.toList with
  | nil => exact (hw he).elim
  | cons p l => exact ⟨p,List.mem_cons_self,by simp [locatedHeadIndex,he]⟩

theorem finite_wordStemTemplates {A : Type*} (L : ℕ → Finset A) (d : ℕ) :
    {raw | WordStemTemplates L d raw}.Finite := by
  classical
  let letters := (Finset.range d).biUnion fun i => (L i).image some
  let S : Finset (ℕ × Option A) := (Finset.range d).product letters
  let F : Set (LocatedWord A) :=
    FreeMonoid.ofList '' {l : List (ℕ × Option A) | l.length≤d ∧ ∀ p∈l, p∈(S:Set _)}
  have hF : F.Finite := (finite_lists_of_finite S.finite_toSet d).image _
  apply (finite_lists_of_finite hF d).subset
  intro raw hraw
  have hHead (w : LocatedWord A) (hw : w∈raw) :
      ∃ p ∈ w.toList, p.1 = locatedHeadIndex w :=
    locatedHeadIndex_some w (hraw.2 w hw).1
  refine ⟨?_,fun w hw => ?_⟩
  · apply list_length_le_of_bounded_indices locatedHeadIndex
    · replace hRaw := List.pairwise_iff_getElem.mp hraw.1
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj hij
      obtain ⟨p,hp,he⟩ := hHead raw[i] (List.getElem_mem hi)
      obtain ⟨q,hq,he'⟩ := hHead raw[j] (List.getElem_mem hj)
      rw [← he,← he']
      exact hRaw i j hi hj hij p hp q hq
    · intro w hw
      obtain ⟨p,hp,he⟩ := hHead w hw
      exact he ▸ (hraw.2 w hw).2.2.2 p hp
  · refine ⟨w.toList,⟨list_length_le_of_bounded_indices Prod.fst (hraw.2 w hw).2.2.1.1
      (hraw.2 w hw).2.2.2,fun p hp => ?_⟩,FreeMonoid.ofList_toList w⟩
    have hpt : p.1 < d := (hraw.2 w hw).2.2.2 p hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr hpt,Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_range.mpr hpt,?_⟩⟩
    cases ho : p.2 with
    | none => exact ((hraw.2 w hw).2.1 p hp ho).elim
    | some a => exact Finset.mem_image.mpr ⟨a,((hraw.2 w hw).2.2.1.2 p hp).2 a ho,rfl⟩

theorem finite_wordStems {A : Type*} (L : ℕ → Finset A)
    (x : LocatedWordSequence A) (d : ℕ) : (wordStems L x d).Finite :=
  (finite_wordStemTemplates L d).image _

theorem expandLocated_eq_of_below {A : Type*} (x y : LocatedWordSequence A) {d : ℕ}
    (hEq : ∀ n<d, x.word n = y.word n) (w : LocatedWord A)
    (hw : ∀ p ∈ w.toList, p.1<d) : expandLocated x.word w = expandLocated y.word w := by
  apply FreeMonoid.toList.injective
  rw [expandLocated_toList,expandLocated_toList]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [hEq p.1 (hw p hp)]

theorem wordStems_eq_of_prefix {A : Type*} (L : ℕ → Finset A)
    (x y : LocatedWordSequence A) {d : ℕ}
    (hEq : ∀ n<d, x.word n = y.word n) : wordStems L x d = wordStems L y d := by
  have hc (raw : List (LocatedWord A)) (hraw : WordStemTemplates L d raw) :
      raw.map (expandLocated x.word) = raw.map (expandLocated y.word) := by
    apply List.map_congr_left
    exact fun w hw => expandLocated_eq_of_below x y hEq w (hraw.2 w hw).2.2.2
  ext stem
  constructor
  · rintro ⟨raw,hraw,rfl⟩
    exact ⟨raw,hraw,(hc raw hraw).symm⟩
  · rintro ⟨raw,hraw,rfl⟩
    exact ⟨raw,hraw,hc raw hraw⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordStems

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordCones
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def wordPrefix {A : Type*} (x : LocatedWordSequence A) (m : ℕ) : List (LocatedWord A) :=
  List.ofFn fun i : Fin m => x.word i

@[simp] theorem wordPrefix_length {A : Type*} (x : LocatedWordSequence A) (m : ℕ) :
    (wordPrefix x m).length=m := by simp [wordPrefix]

def wordCone {A : Type*} (L : ℕ → Finset A) (s : List (LocatedWord A))
    (x : LocatedWordSequence A) (d : ℕ) : Set (LocatedWordSequence A) :=
  {y | IsConstantWordSequence y ∧ LocatedWordReduction L x y ∧ wordPrefix y s.length=s ∧
    ∀ n≥s.length, ∀ i, locatedUses x (y.word n) i → d ≤ i}





theorem wordCone_stems {A : Type*} {L : ℕ → Finset A} (x y : LocatedWordSequence A)
    (hx : IsVariableWordSequence x) (hy : IsConstantWordSequence y) (hr : LocatedWordReduction L x y)
    (m d : ℕ) (hSupport : ∀ (n : ℕ), n<m → ∀ i, locatedUses x (y.word n) i → i<d) :
    wordPrefix y m ∈ wordStems L x d := by
  obtain ⟨z,hz,he⟩ := hr
  refine ⟨wordPrefix z m,⟨?_,?_⟩,?_⟩
  · rw [wordPrefix,List.pairwise_ofFn]
    intro i j hij
    exact z.separated _ _ hij
  · intro w hw
    unfold wordPrefix at hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    refine ⟨z.nonempty _,constantBlockChoices x hx (by rw [he]; exact hy _),?_,?_⟩
    · refine ⟨(hz j).1,fun p hp => ⟨Nat.zero_le _,((hz j).2 p hp).2⟩⟩
    · intro p hp
      exact hSupport j.val j.isLt p.1 ((locatedUses_reduct_iff x y z he j p.1).mpr ⟨p,hp,rfl⟩)
  · simp [wordPrefix,List.map_ofFn,Function.comp_def,he]

theorem exists_wordCut_after {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (hr : LocatedWordReduction L x y) (j : ℕ) :
    ∃ d : ℕ, j<d ∧
      (∀ n ≤ j, ∀ i, locatedUses x (y.word n) i → i < d) ∧
      (∀ n > j, ∀ i, locatedUses x (y.word n) i → d ≤ i) := by
  classical
  let S := (locatedUses_finite hr j).toFinset
  obtain ⟨i,hj,hi⟩ := locatedUses_has_index hr j
  have hip : i ∈ S := (locatedUses_finite hr j).mem_toFinset.mpr hi
  have hS : S.Nonempty := ⟨i,hip⟩
  let m := S.max' hS
  have hm := Finset.max'_mem S hS
  have hUsed : locatedUses x (y.word j) m := (locatedUses_finite hr j).mem_toFinset.mp hm
  have hjm := hj.trans (Finset.le_max' S i hip)
  refine ⟨m+1,by omega,fun n hn t ht => ?_,fun n hn t ht =>
    supports_of_reduct_before hr hn hUsed ht⟩
  rcases lt_or_eq_of_le hn with hlt | rfl
  · exact (supports_of_reduct_before hr hlt ht hUsed).trans (Nat.lt_succ_self _)
  · exact Nat.lt_succ_of_le (Finset.le_max' S t ((locatedUses_finite hr _).mem_toFinset.mpr ht))

theorem wordCone_at_prefix {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (hx : IsVariableWordSequence x) (hy : IsConstantWordSequence y)
    (hr : LocatedWordReduction L x y) (j : ℕ) :
    ∃ d : ℕ, j<d ∧ wordPrefix y (j+1) ∈ wordStems L x d ∧
      y ∈ wordCone L (wordPrefix y (j+1)) x d := by
  obtain ⟨d,hd,hBelow,hAbove⟩ := exists_wordCut_after hr j
  exact ⟨d,hd,wordCone_stems x y hx hy hr _ _ (fun n hn => hBelow n (Nat.le_of_lt_succ hn)),
    hy,hr,by simp,by simpa using hAbove⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordCones

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordAmalgamation
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem templateIndex_ge {A : Type*} {L : ℕ → Finset A} {d : ℕ} {raw : List (LocatedWord A)}
    (h : WordStemTemplates L d raw) (n : ℕ) (hn : n<raw.length) :
    ∀ p ∈ (raw[n]).toList, n ≤ p.1 := by
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    intro p hp
    have hn' : n<raw.length := (Nat.lt_succ_self n).trans hn
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _
      (h.2 raw[n] (List.getElem_mem hn')).1
    have hbefore := List.pairwise_iff_getElem.mp h.1 n (n+1) hn' hn (Nat.lt_succ_self n) q hq p hp
    exact (Nat.succ_le_succ (ih hn' q hq)).trans hbefore

theorem prefix_reading_template {A : Type*} {L : ℕ → Finset A}
    {y z : LocatedWordSequence A} {s : List (LocatedWord A)} {d : ℕ}
    (hs : s∈wordStems L y d) (hc : wordPrefix z s.length=s) {n : ℕ} (hn : n<s.length) :
    ∃ w : LocatedWord A, w∈locatedTail L n ∧ w.toList ≠ [] ∧
      expandLocated y.word w = z.word n := by
  obtain ⟨raw,hraw,hEq⟩ := hs
  have hr : n<raw.length := by rw [← List.length_map (f := expandLocated y.word),hEq]; exact hn
  let w := raw[n]
  have hw := hraw.2 w (List.getElem_mem hr)
  have he : expandLocated y.word w = z.word n := by
    have h := congrArg (·[n]?) (hEq.trans hc.symm)
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hr,wordPrefix,
      List.getElem?_ofFn,Option.map_some,Option.some.injEq,dif_pos hn] using h
  exact ⟨w,⟨hw.2.2.1.1,fun p hp => ⟨templateIndex_ge hraw n hr p hp,
    (hw.2.2.1.2 p hp).2⟩⟩,hw.1,he⟩

def spliceWordTail {A : Type*} (x z : LocatedWordSequence A) (d e n : ℕ) : LocatedWord A :=
  if n<d then x.word n else z.word (e+n)

def rawSpliceWordTail {A : Type*} (z : LocatedWordSequence A) (d e : ℕ) : LocatedWordSequence A where
  word := spliceWordTail locatedIdentity z d e
  nonempty n := by
    by_cases hn : n<d
    · simpa [spliceWordTail,hn] using (locatedIdentity (A := A)).nonempty n
    · simpa [spliceWordTail,hn] using z.nonempty (e+n)
  ordered n := by
    by_cases hn : n<d
    · simpa [spliceWordTail,hn] using (locatedIdentity (A := A)).ordered n
    · simpa [spliceWordTail,hn] using z.ordered (e+n)
  separated i j hij := by
    intro p hp q hq
    by_cases hi : i<d
    · have he : p = (i,none) := by simpa [spliceWordTail,hi,locatedIdentity] using hp
      subst p
      by_cases hj : j<d
      · have he : q = (j,none) := by simpa [spliceWordTail,hj,locatedIdentity] using hq
        simpa [he] using hij
      · exact hij.trans_le ((Nat.le_add_left j e).trans
          (z.mem_ge _ (by simpa [spliceWordTail,hj] using hq)))
    · have hj : ¬ j<d := by omega
      exact z.separated _ _ (Nat.add_lt_add_left hij _) p
        (by simpa [spliceWordTail,hi] using hp) q (by simpa [spliceWordTail,hj] using hq)

theorem rawSpliceWordTail_valid {A : Type*} (L : ℕ → Finset A)
    (z : LocatedWordSequence A) (hZ : ∀ n, z.word n ∈ locatedTail L n) (d e : ℕ) :
    ∀ n, (rawSpliceWordTail z d e).word n ∈ locatedTail L n := by
  intro n
  change spliceWordTail locatedIdentity z d e n ∈ _
  by_cases hn : n<d
  · simpa [spliceWordTail,hn] using locatedIdentity_valid L n
  · rw [spliceWordTail,if_neg hn]
    exact ⟨(hZ (e+n)).1,fun p hp => ⟨(Nat.le_add_left n e).trans ((hZ _).2 p hp).1,
      ((hZ _).2 p hp).2⟩⟩

theorem expandLocated_eq_of_above {A : Type*} (x y : LocatedWordSequence A) {d : ℕ}
    (hEq : ∀ n≥d, x.word n = y.word n) (w : LocatedWord A)
    (hw : ∀ p∈w.toList, d≤p.1) : expandLocated x.word w = expandLocated y.word w := by
  apply FreeMonoid.toList.injective
  rw [expandLocated_toList,expandLocated_toList]
  unfold List.flatMap
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [hEq p.1 (hw p hp)]

theorem wordCone_amalgamate {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {x y : LocatedWordSequence A} (hx : IsVariableWordSequence x)
    (hy : IsVariableWordSequence y) (hxy : LocatedWordReduction L x y)
    (s : List (LocatedWord A)) (d e : ℕ) (hs : s∈wordStems L y e) :
    ∃ X : LocatedWordSequence A, LocatedWordReduction L x X ∧ IsVariableWordSequence X ∧
      (∀ n<d, X.word n=x.word n) ∧ wordCone L s X d ⊆ wordCone L s y e := by
  obtain ⟨z,hz,he⟩ := hxy
  let v := rawSpliceWordTail z d e
  let X := x.expand v
  have hRoot (n : ℕ) (hn : n<d) : X.word n = x.word n := by
    change expandLocated x.word (spliceWordTail locatedIdentity z d e n) = _
    simpa only [spliceWordTail,if_pos hn] using expandLocated_identityWord x.word n
  have hTail (n : ℕ) (hn : d≤n) : X.word n = y.word (e+n) := by
    change expandLocated x.word (spliceWordTail locatedIdentity z d e n) = _
    simpa only [spliceWordTail,if_neg (not_lt_of_ge hn)] using he (e+n)
  have hVar : IsVariableWordSequence X := by
    intro n
    by_cases hn : n<d
    · rw [hRoot n hn]; exact hx n
    · rw [hTail n (Nat.le_of_not_gt hn)]; exact hy _
  refine ⟨X,⟨v,rawSpliceWordTail_valid L z hz d e,fun _ => rfl⟩,hVar,hRoot,?_⟩
  intro t ht
  obtain ⟨w,hw,hwEq⟩ := ht.2.1
  have hCut (n : ℕ) (hn : s.length≤n) (p : ℕ×Option A) (hp : p∈(w.word n).toList) : d≤p.1 :=
    ht.2.2.2 n hn p.1 ((locatedUses_reduct_iff X t w hwEq n p.1).mpr ⟨p,hp,rfl⟩)
  have hEval (n : ℕ) (hn : s.length≤n) :
      expandLocated y.word (shiftLocatedWord e (w.word n)) = t.word n := by
    rw [expandLocated_shift,← hwEq n]
    exact expandLocated_eq_of_above (y.drop e) X
      (fun i hi => (hTail i hi).symm) _ (hCut n hn)
  have hTerm (n : ℕ) :
      ∃ u : LocatedWord A, u∈locatedTail L n ∧ u.toList ≠ [] ∧
        expandLocated y.word u=t.word n := by
    by_cases hn : n<s.length
    · exact prefix_reading_template hs ht.2.2.1 hn
    · have hValid : w.word n ∈ locatedTail (fun i => L (e+i)) n :=
        ⟨(hw n).1,fun p hp => ⟨((hw n).2 p hp).1,
          fun a ha => hL (Nat.le_add_left _ _) (((hw n).2 p hp).2 a ha)⟩⟩
      have heq := shiftLocatedWord_valid L e n hValid
      refine ⟨shiftLocatedWord e (w.word n),
        ⟨heq.1,fun p hp => ⟨(Nat.le_add_left _ _).trans (heq.2 p hp).1,(heq.2 p hp).2⟩⟩,
        by simpa [shiftLocatedWord_toList] using w.nonempty n,hEval n (Nat.le_of_not_gt hn)⟩
  have hRed := wordSequence_of_pointwise_reductions hTerm
  refine ⟨ht.1,hRed,ht.2.2.1,fun n hn j hj => ?_⟩
  rw [← hEval n hn,locatedUses_expand_iff] at hj
  obtain ⟨p,hp,rfl⟩ := hj
  rw [shiftLocatedWord_toList,List.mem_map] at hp
  obtain ⟨q,hq,rfl⟩ := hp
  exact Nat.le_add_right _ _

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordAmalgamation

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordDecision
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

def wordFreeCone {A : Type*} (L : ℕ → Finset A) (s : List (LocatedWord A))
    (x : LocatedWordSequence A) : Set (LocatedWordSequence A) :=
  {y | IsConstantWordSequence y ∧ LocatedWordReduction L x y ∧ wordPrefix y s.length=s}

def WordCut {A : Type*} (L : ℕ → Finset A) (s : List (LocatedWord A))
    (x : LocatedWordSequence A) (d : ℕ) : Prop :=
  s ∈ wordStems L x d ∧ ∀ e : ℕ, e < d → s ∉ wordStems L x e

theorem wordCut_exists {A : Type*} {L : ℕ → Finset A} (s : List (LocatedWord A))
    (x : LocatedWordSequence A) (h : ∃ d, s ∈ wordStems L x d) :
    ∃ d, WordCut L s x d := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ hlt => Nat.find_min h hlt⟩

theorem wordCut_preserved {A : Type*} {L : ℕ → Finset A} {s : List (LocatedWord A)}
    {x y : LocatedWordSequence A} {d : ℕ} (h : WordCut L s x d)
    (hEq : ∀ n<d, x.word n=y.word n) : WordCut L s y d := by
  refine ⟨(wordStems_eq_of_prefix L x y hEq) ▸ h.1,fun e he => ?_⟩
  rw [← wordStems_eq_of_prefix L x y (fun n hn => hEq n (hn.trans he))]
  exact h.2 e he

theorem nil_wordStems {A : Type*} (L : ℕ → Finset A) (x : LocatedWordSequence A) :
    [] ∈ wordStems L x 0 :=
  ⟨[],⟨List.Pairwise.nil,by simp⟩,rfl⟩

theorem wordFreeCone_eq_at_cut {A : Type*} {L : ℕ → Finset A} {s : List (LocatedWord A)}
    {x : LocatedWordSequence A} (hx : IsVariableWordSequence x) {d : ℕ}
    (hs : WordCut L s x d) : wordFreeCone L s x = wordCone L s x d := by
  ext y
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2,?_⟩,fun h => ⟨h.1,h.2.1,h.2.2.1⟩⟩
  intro n hn i hi
  by_cases sz : s=[]
  · have hd : d=0 := by
      by_contra hd
      exact hs.2 0 (Nat.pos_of_ne_zero hd) (sz.symm ▸ nil_wordStems L x)
    omega
  · let j := s.length-1
    have hLen : j+1=s.length := by
      have h := List.length_pos_of_ne_nil sz
      omega
    obtain ⟨e,_,hStem,hCone⟩ := wordCone_at_prefix hx h.1 h.2.1 j
    rw [hLen,h.2.2] at hStem hCone
    have hde : d≤e := by
      by_contra hde
      exact hs.2 e (by omega) hStem
    exact hde.trans (hCone.2.2.2 n hn i hi)

theorem wordFreeCone_mono {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {s : List (LocatedWord A)} {x y : LocatedWordSequence A} (hxy : LocatedWordReduction L x y) :
    wordFreeCone L s y ⊆ wordFreeCone L s x :=
  fun _ h => ⟨h.1,LocatedWordReduction.trans hL hxy h.2.1,h.2.2⟩

def WordRejects {A : Type*} (L : ℕ → Finset A) (C : Set (LocatedWordSequence A))
    (s : List (LocatedWord A)) (x : LocatedWordSequence A) : Prop :=
  ∀ y, LocatedWordReduction L x y → IsVariableWordSequence y → ∀ d,
    s ∈ wordStems L y d → ¬ wordCone L s y d ⊆ C

def WordDecides {A : Type*} (L : ℕ → Finset A) (C : Set (LocatedWordSequence A))
    (s : List (LocatedWord A)) (x : LocatedWordSequence A) : Prop :=
  wordFreeCone L s x ⊆ C ∨ WordRejects L C s x

theorem WordRejects.mono {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {C : Set (LocatedWordSequence A)} {s : List (LocatedWord A)} {x y : LocatedWordSequence A}
    (h : WordRejects L C s x) (hxy : LocatedWordReduction L x y) : WordRejects L C s y :=
  fun z hyz => h z (LocatedWordReduction.trans hL hxy hyz)

theorem WordDecides.mono {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    {C : Set (LocatedWordSequence A)} {s : List (LocatedWord A)} {x y : LocatedWordSequence A}
    (h : WordDecides L C s x) (hxy : LocatedWordReduction L x y) : WordDecides L C s y :=
  h.imp ((wordFreeCone_mono hL hxy).trans) (fun hr => hr.mono hL hxy)

structure WordRefinement {A : Type*} (L : ℕ → Finset A) (d : ℕ)
    (x y : LocatedWordSequence A) : Prop where
  red : LocatedWordReduction L x y
  isVariable : IsVariableWordSequence y
  same : ∀ n<d, x.word n=y.word n

theorem WordRefinement.refl {A : Type*} (L : ℕ → Finset A) (d : ℕ)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) : WordRefinement L d x x :=
  ⟨LocatedWordReduction.refl L x,hx,fun _ _ => rfl⟩

theorem WordRefinement.trans {A : Type*} {L : ℕ → Finset A} (hL : Monotone L) {d : ℕ}
    {x y z : LocatedWordSequence A} (h : WordRefinement L d x y) (h' : WordRefinement L d y z) :
    WordRefinement L d x z :=
  ⟨LocatedWordReduction.trans hL h.red h'.red,h'.isVariable,fun n hn => (h.same n hn).trans (h'.same n hn)⟩

theorem exists_deciding_word_cut {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (C : Set (LocatedWordSequence A)) (s : List (LocatedWord A)) (x : LocatedWordSequence A)
    (hx : IsVariableWordSequence x) (d : ℕ) (hs : WordCut L s x d) :
    ∃ y, WordRefinement L d x y ∧ WordDecides L C s y := by
  classical
  by_cases h : WordRejects L C s x
  · exact ⟨x,WordRefinement.refl L d x hx,Or.inr h⟩
  · have he : ∃ y, LocatedWordReduction L x y ∧ IsVariableWordSequence y ∧
        ∃ e, s∈wordStems L y e ∧ wordCone L s y e⊆C := by
      unfold WordRejects at h
      push Not at h
      exact h
    obtain ⟨y,hxy,hy,e,hs',ha⟩ := he
    obtain ⟨z,hxz,hz,hSame,hSub⟩ := wordCone_amalgamate hL hx hy hxy s d e hs'
    have hCut := wordCut_preserved hs (fun n hn => (hSame n hn).symm)
    refine ⟨z,⟨hxz,hz,fun n hn => (hSame n hn).symm⟩,Or.inl ?_⟩
    rw [wordFreeCone_eq_at_cut hz hCut]
    exact hSub.trans ha

theorem thin_word_cut {A J : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (d : ℕ) (P : J → LocatedWordSequence A → Prop)
    (hMono : ∀ j {x y}, WordRefinement L d x y → P j x → P j y)
    (S : Finset J) (x : LocatedWordSequence A) (hx : IsVariableWordSequence x)
    (hStep : ∀ j∈S, ∀ y, WordRefinement L d x y → ∃ z, WordRefinement L d y z ∧ P j z) :
    ∃ y, WordRefinement L d x y ∧ ∀ j∈S, P j y := by
  classical
  have h (T : Finset J) (hTS : T⊆S) : ∃ y, WordRefinement L d x y ∧ ∀ j∈T, P j y := by
    induction T using Finset.induction with
    | empty => exact ⟨x,WordRefinement.refl L d x hx,by simp⟩
    | insert j T hj ih =>
      obtain ⟨y,hxy,hY⟩ := ih (fun k hk => hTS (Finset.mem_insert_of_mem hk))
      obtain ⟨z,hyz,hZ⟩ := hStep j (hTS (Finset.mem_insert_self _ _)) y hxy
      refine ⟨z,hxy.trans hL hyz,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hZ
      · exact hMono k hyz (hY k hk)
  exact h S subset_rfl



theorem exists_word_fusion_after {A : Type*} {L : ℕ → Finset A}
    (P : ℕ → LocatedWordSequence A → Prop) (d₀ : ℕ)
    (hStep : ∀ n ≥ d₀, ∀ x, IsVariableWordSequence x →
      ∃ y, WordRefinement L n x y ∧ P n y)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) :
    ∃ U : ℕ → LocatedWordSequence A, U 0 = x ∧
      (∀ n, IsVariableWordSequence (U n)) ∧
      (∀ n, WordRefinement L n (U n) (U (n+1))) ∧
      (∀ n ≥ d₀, P n (U (n+1))) ∧ U d₀ = x := by
  classical
  let S := {x : LocatedWordSequence A // IsVariableWordSequence x}
  let step (n : ℕ) (x : S) : S :=
    if hn : d₀≤n then
      ⟨(hStep n hn x.val x.property).choose,(hStep n hn x.val x.property).choose_spec.1.isVariable⟩
    else x
  let U : ℕ → S := Nat.rec ⟨x,hx⟩ step
  have hEarly (n : ℕ) (hn : n≤d₀) : U n = ⟨x,hx⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step n (U n) = _
      simpa only [step,dif_neg (by omega : ¬d₀≤n)] using ih (Nat.le_of_succ_le hn)
  refine ⟨fun n => (U n).val,rfl,fun n => (U n).property,fun n => ?_,fun n hn => ?_,?_⟩
  · change WordRefinement L n (U n).val (step n (U n)).val
    by_cases hn : d₀≤n
    · simpa only [step,dif_pos hn] using (hStep n hn _ (U n).property).choose_spec.1
    · simpa only [step,dif_neg hn] using WordRefinement.refl L n _ (U n).property
  · change P n (step n (U n)).val
    simpa only [step,dif_pos hn] using (hStep n hn _ (U n).property).choose_spec.2
  · exact congrArg Subtype.val (hEarly d₀ le_rfl)

theorem wordStems_take {A : Type*} {L : ℕ → Finset A} {x : LocatedWordSequence A}
    {d : ℕ} {s : List (LocatedWord A)} (hs : s∈wordStems L x d) (n : ℕ) :
    s.take n ∈ wordStems L x d := by
  obtain ⟨raw,hraw,rfl⟩ := hs
  refine ⟨raw.take n,⟨hraw.1.sublist (List.take_sublist n raw),
    fun w hw => hraw.2 w (List.mem_of_mem_take hw)⟩,?_⟩
  exact List.map_take

theorem wordCut_monotone_take {A : Type*} {L : ℕ → Finset A} {x : LocatedWordSequence A}
    {d e n : ℕ} {s : List (LocatedWord A)} (he : WordCut L s x e)
    (hd : WordCut L (s.take n) x d) : d≤e := by
  by_contra ho
  exact hd.2 e (by omega) (wordStems_take he.1 n)

theorem exists_deciding_words {A : Type*} {L : ℕ → Finset A}
    (hL : Monotone L) (C : Set (LocatedWordSequence A))
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) (d₀ : ℕ) :
    ∃ y, WordRefinement L d₀ x y ∧
      ∀ (s : List (LocatedWord A)) (d : ℕ), d₀≤d → WordCut L s y d → WordDecides L C s y := by
  classical
  let P (d : ℕ) (x : LocatedWordSequence A) :=
    ∀ s : List (LocatedWord A), WordCut L s x d → WordDecides L C s x
  have hStage (d : ℕ) (_ : d₀≤d) (u : LocatedWordSequence A)
      (hu : IsVariableWordSequence u) : ∃ v, WordRefinement L d u v ∧ P d v := by
    let S := (finite_wordStems L u d).toFinset
    let Q (s : List (LocatedWord A)) (v : LocatedWordSequence A) :=
      WordCut L s v d → WordDecides L C s v
    have hMono (s : List (LocatedWord A)) {v w : LocatedWordSequence A}
        (hv : WordRefinement L d v w) (hQ : Q s v) : Q s w :=
      fun hc => (hQ (wordCut_preserved hc (fun n hn => (hv.same n hn).symm))).mono hL hv.red
    obtain ⟨v,huv,hQ⟩ := thin_word_cut hL d Q hMono S u hu (by
      intro s _ v huv
      by_cases hs : WordCut L s v d
      · obtain ⟨w,hvw,hD⟩ := exists_deciding_word_cut hL C s v huv.isVariable d hs
        exact ⟨w,hvw,fun _ => hD⟩
      · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun h => (hs h).elim⟩)
    refine ⟨v,huv,fun s hs => hQ s ((finite_wordStems L u d).mem_toFinset.mpr ?_) hs⟩
    rw [wordStems_eq_of_prefix L u v huv.same]
    exact hs.1
  obtain ⟨U,hU0,hUv,hU,hP,hInitial⟩ := exists_word_fusion_after P d₀ hStage x hx
  let move (n : ℕ) := (hU n).red
  let stay (n i : ℕ) (hi : i<n) := ((hU n).same i hi).symm
  let y := wordFusionLimit U stay
  have hy : IsVariableWordSequence y := wordFusionLimit_variable U stay hUv
  have hStart : WordRefinement L d₀ x y := by
    rw [← hInitial]
    exact ⟨wordFusionLimit_reduces hL U move stay _,hy,
      fun n hn => (wordFusionLimit_preserves U stay _ _ hn).symm⟩
  refine ⟨y,hStart,fun s d hd hs => ?_⟩
  have hCut : WordCut L s (U (d+1)) d := wordCut_preserved hs (fun n hn =>
    wordFusionLimit_preserves U stay _ _ (hn.trans (Nat.lt_succ_self _)))
  exact (hP d hd s hCut).mono hL (wordFusionLimit_reduces hL U move stay _)

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordDecision

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordRejection
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem wordPrefix_succ {A : Type*} (x : LocatedWordSequence A) (n : ℕ) :
    wordPrefix x (n+1) = wordPrefix x n ++ [x.word n] := by
  rw [wordPrefix,List.ofFn_succ',List.concat_eq_append]
  rfl

theorem wordPrefix_take {A : Type*} (x : LocatedWordSequence A) {n m : ℕ} (h : n≤m) :
    (wordPrefix x m).take n = wordPrefix x n := by
  induction m with
  | zero =>
    have : n=0 := by omega
    subst n
    simp [wordPrefix]
  | succ m ih =>
    by_cases hn : n≤m
    · rw [wordPrefix_succ,List.take_append_of_le_length (by simpa using hn),ih hn]
    · have : n=m+1 := by omega
      subst n
      simp [List.take_of_length_le]

theorem prefix_cut_exists {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    (hx : IsVariableWordSequence x) (hy : IsConstantWordSequence y)
    (hr : LocatedWordReduction L x y) (n : ℕ) :
    ∃ d, WordCut L (wordPrefix y n) x d := by
  apply wordCut_exists
  cases n with
  | zero => exact ⟨0,by simpa [wordPrefix] using nil_wordStems L x⟩
  | succ n =>
    obtain ⟨d,_,hd,_⟩ := wordCone_at_prefix hx hy hr n
    exact ⟨d,hd⟩

theorem wordRejects_not_accept {A : Type*} {L : ℕ → Finset A}
    {C : Set (LocatedWordSequence A)} {s : List (LocatedWord A)} {x : LocatedWordSequence A}
    (hx : IsVariableWordSequence x) {d : ℕ} (hs : WordCut L s x d)
    (hReject : WordRejects L C s x) :
    ¬ wordFreeCone L s x⊆C := by
  rw [wordFreeCone_eq_at_cut hx hs]
  exact hReject x (LocatedWordReduction.refl L x) hx d hs.1

theorem wordCut_read_ge_length {A : Type*} {L : ℕ → Finset A}
    {x y : LocatedWordSequence A} {n d : ℕ} (hr : LocatedWordReduction L x y)
    (hd : WordCut L (wordPrefix y (n+1)) x d) :
    n<d := by
  obtain ⟨u,hU,hEq⟩ := hd.1
  have hu : n<u.length := by
    rw [← List.length_map (f := expandLocated x.word),hEq,wordPrefix_length]
    omega
  have hEq' : expandLocated x.word (u[n]) = y.word n := by
    have h := congrArg (·[n]?) hEq
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hu,wordPrefix,List.getElem?_ofFn,
      Option.map_some,Option.some.injEq,dif_pos (Nat.lt_succ_self n)] using h
  obtain ⟨i,hn,hi⟩ := locatedUses_has_index hr n
  rw [← hEq',locatedUses_expand_iff] at hi
  obtain ⟨p,hp,rfl⟩ := hi
  exact hn.trans_lt ((hU.2 _ (List.getElem_mem hu)).2.2.2 p hp)

theorem refinement_decides_reader_prefix {A : Type*} {L : ℕ → Finset A}
    (hL : Monotone L) {C : Set (LocatedWordSequence A)}
    {base x y : LocatedWordSequence A} {d₀ d n m : ℕ} (hbase : IsVariableWordSequence base)
    (hDec : ∀ s d, d₀≤d → WordCut L s base d → WordDecides L C s base)
    (hx : WordRefinement L d₀ base x) (hy : IsConstantWordSequence y)
    (hxy : LocatedWordReduction L x y)
    (hd : d₀≤d) (hcut : WordCut L (wordPrefix y n) x d) (hnm : n≤m) :
    WordDecides L C (wordPrefix y m) x := by
  have hRed := LocatedWordReduction.trans hL hx.red hxy
  obtain ⟨e,he⟩ := prefix_cut_exists hbase hy hRed m
  have hMin : d₀≤e := by
    by_contra hn
    have he₀ : e<d₀ := by omega
    have hSmall : wordPrefix y n ∈ wordStems L base e := by
      have hGet := wordStems_take he.1 n
      rwa [wordPrefix_take y hnm] at hGet
    apply hcut.2 e (he₀.trans_le hd)
    rw [← wordStems_eq_of_prefix L base x (fun k hk => hx.same k (hk.trans he₀))]
    exact hSmall
  exact (hDec _ _ hMin he).mono hL hx.red

theorem wordRejects_one_step {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} {base x : LocatedWordSequence A} {d₀ d : ℕ}
    (hbase : IsVariableWordSequence base)
    (hDec : ∀ s d, d₀≤d → WordCut L s base d → WordDecides L C s base)
    (hx : WordRefinement L d₀ base x) (hd : d₀≤d)
    (s : List (LocatedWord A)) (hs : WordCut L s x d)
    (hr : WordRejects L C s x) :
    ∃ u, WordRefinement L d x u ∧
      ∀ y∈wordFreeCone L s u, WordRejects L C (wordPrefix y (s.length+1)) u := by
  classical
  let q (w : LocatedWord A) := decide (wordFreeCone L (s++[w]) x ⊆ C)
  obtain ⟨u,b,hRed,hVar,hSame,hSpan⟩ :=
    exists_homogeneous_preserving_word_cut L hL hAll x hx.isVariable d q
  let hu : WordRefinement L d x u := ⟨hRed,hVar,fun n hn => (hSame n hn).symm⟩
  have hCut := wordCut_preserved hs hu.same
  have hNext (y : LocatedWordSequence A) (hy : y∈wordFreeCone L s u) :
      q (y.word s.length) = b := by
    have hCone := (wordFreeCone_eq_at_cut hVar hCut) ▸ hy
    obtain ⟨z,hz,hzEq⟩ := hy.2.1
    have hAt : z.word s.length ∈ locatedTail L d :=
      ⟨(hz _).1,fun p hp => ⟨hCone.2.2.2 _ le_rfl p.1
        ((locatedUses_reduct_iff u y z hzEq _ _).mpr ⟨p,hp,rfl⟩),
        ((hz _).2 p hp).2⟩⟩
    apply hSpan
    rw [← hzEq s.length]
    exact locatedFiniteSpan_of_expansion u hVar _ hAt (z.nonempty _) (by rw [hzEq]; exact hy.1 _)
  have hb : b=false := by
    cases b with
    | false => rfl
    | true =>
      have hAcc : wordFreeCone L s u ⊆ C := by
        intro y hy
        have he := hNext y hy
        have hsub : wordFreeCone L (s++[y.word s.length]) x ⊆ C := of_decide_eq_true he
        have hY : y∈wordFreeCone L (s++[y.word s.length]) x :=
          ⟨hy.1,LocatedWordReduction.trans hL hRed hy.2.1,by
            rw [List.length_append,List.length_singleton,wordPrefix_succ,hy.2.2]⟩
        exact hsub hY
      exact ((wordRejects_not_accept hVar hCut (hr.mono hL hRed)) hAcc).elim
  refine ⟨u,hu,fun y hy => ?_⟩
  have hNo : ¬ wordFreeCone L (s++[y.word s.length]) x⊆C := of_decide_eq_false ((hNext y hy).trans hb)
  have hCut' : WordCut L (wordPrefix y s.length) x d := hy.2.2.symm ▸ hs
  have hD := refinement_decides_reader_prefix hL hbase hDec hx hy.1
    (LocatedWordReduction.trans hL hRed hy.2.1) hd hCut' (Nat.le_succ _)
  rw [wordPrefix_succ,hy.2.2] at hD ⊢
  exact (hD.resolve_left hNo).mono hL hRed

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordRejection

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordTopology
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

instance {A : Type*} : TopologicalSpace (LocatedWord A) := ⊥

instance {A : Type*} : DiscreteTopology (LocatedWord A) := ⟨rfl⟩

instance {A : Type*} : MeasurableSpace (LocatedWord A) := borel _

instance {A : Type*} : BorelSpace (LocatedWord A) := ⟨rfl⟩

instance {A : Type*} : DiscreteMeasurableSpace (LocatedWord A) :=
  ⟨fun s => (isOpen_discrete s).measurableSet⟩

instance {A : Type*} : TopologicalSpace (LocatedWordSequence A) :=
  TopologicalSpace.induced LocatedWordSequence.word inferInstance

instance {A : Type*} : MeasurableSpace (LocatedWordSequence A) := borel _

instance {A : Type*} : BorelSpace (LocatedWordSequence A) := ⟨rfl⟩

theorem continuous_locatedWordSequence {A : Type*} :
    Continuous (@LocatedWordSequence.word A) := continuous_induced_dom

theorem continuous_locatedWord_at {A : Type*} (n : ℕ) :
    Continuous (fun x : LocatedWordSequence A => x.word n) :=
  (continuous_apply n).comp continuous_locatedWordSequence



end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordTopology

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordOpen
section



set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

theorem WordRefinement.weaken {A : Type*} {L : ℕ → Finset A} {x y : LocatedWordSequence A}
    {d e : ℕ} (h : WordRefinement L d x y) (he : e≤d) : WordRefinement L e x y :=
  ⟨h.red,h.isVariable,fun i hi => h.same i (hi.trans_le he)⟩

theorem word_fusion_keeps_start {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (U : ℕ → LocatedWordSequence A) (d : ℕ) (hv : IsVariableWordSequence (U d))
    (hStep : ∀ n, WordRefinement L n (U n) (U (n+1))) :
    ∀ n≥d, WordRefinement L d (U d) (U n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact WordRefinement.refl L d _ hv
  | succ n hn ih => exact ih.trans hL ((hStep n).weaken hn)

theorem exists_rejecting_word_refinement {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} (x : LocatedWordSequence A) (hx : IsVariableWordSequence x)
    (s : List (LocatedWord A)) (d₀ : ℕ) (hs : WordCut L s x d₀)
    (hDec : ∀ t d, d₀≤d → WordCut L t x d → WordDecides L C t x)
    (hRej : WordRejects L C s x) :
    ∃ z, WordRefinement L d₀ x z ∧ ∀ y∈wordFreeCone L s z,
      ∀ n≥s.length, WordRejects L C (wordPrefix y n) z := by
  classical
  let Q (d : ℕ) (t : List (LocatedWord A)) (v : LocatedWordSequence A) :=
    WordCut L t v d → (¬ wordFreeCone L t v ⊆ C) →
      ∀ y∈wordFreeCone L t v, WordRejects L C (wordPrefix y (t.length+1)) v
  let P (d : ℕ) (v : LocatedWordSequence A) :=
    WordRefinement L d₀ x v → ∀ t, Q d t v
  have hStage (d : ℕ) (hd : d₀≤d) (u : LocatedWordSequence A)
      (hu : IsVariableWordSequence u) : ∃ v, WordRefinement L d u v ∧ P d v := by
    by_cases hStart : WordRefinement L d₀ x u
    · let S := (finite_wordStems L u d).toFinset
      have hQMono (t : List (LocatedWord A)) {v w : LocatedWordSequence A}
          (hvw : WordRefinement L d v w) (hQ : Q d t v) : Q d t w := by
        intro hcut hN y hy
        have hCut' := wordCut_preserved hcut (fun i hi => (hvw.same i hi).symm)
        have hSub := wordFreeCone_mono (s := t) hL hvw.red
        exact (hQ hCut' (fun h => hN (hSub.trans h)) y (hSub hy)).mono hL hvw.red
      obtain ⟨v,huv,hV⟩ := thin_word_cut hL d (Q d) hQMono S u hu (by
        intro t _ v huv
        by_cases hcut : WordCut L t v d
        · by_cases hA : wordFreeCone L t v⊆C
          · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun _ hn => (hn hA).elim⟩
          · by_cases hY : (wordFreeCone L t v).Nonempty
            · obtain ⟨y,hy⟩ := hY
              have hvBase := hStart.trans hL (huv.weaken hd)
              have hcy : WordCut L (wordPrefix y t.length) v d := hy.2.2.symm ▸ hcut
              have hD := refinement_decides_reader_prefix hL hx hDec hvBase hy.1 hy.2.1 hd hcy le_rfl
              rw [hy.2.2] at hD
              obtain ⟨w,hvw,hW⟩ := wordRejects_one_step hL hAll hx hDec hvBase hd t hcut (hD.resolve_left hA)
              exact ⟨w,hvw,fun _ _ => hW⟩
            · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun _ _ y hy => (hY ⟨y,hy⟩).elim⟩
        · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun h => (hcut h).elim⟩)
      refine ⟨v,huv,fun _ t hcut hn y hy => hV t ((finite_wordStems L u d).mem_toFinset.mpr ?_) hcut hn y hy⟩
      rw [wordStems_eq_of_prefix L u v huv.same]
      exact hcut.1
    · exact ⟨u,WordRefinement.refl L d u hu,fun h => (hStart h).elim⟩
  obtain ⟨U,_,hVar,hU,hP,hInit⟩ := exists_word_fusion_after P d₀ hStage x hx
  let stay (n i : ℕ) (hi : i<n) := ((hU n).same i hi).symm
  let move (n : ℕ) := (hU n).red
  let z := wordFusionLimit U stay
  have hZ (n : ℕ) : LocatedWordReduction L (U n) z :=
    wordFusionLimit_reduces hL U move stay n
  have hz : IsVariableWordSequence z := wordFusionLimit_variable U stay hVar
  have hStart : WordRefinement L d₀ x z := by
    rw [← hInit]
    exact ⟨hZ _,hz,fun i hi => (wordFusionLimit_preserves U stay _ _ hi).symm⟩
  have hXSub (n : ℕ) (hn : d₀≤n) : WordRefinement L d₀ x (U n) := by
    have h := word_fusion_keeps_start hL U d₀ (hVar d₀) hU n hn
    rwa [hInit] at h
  refine ⟨z,hStart,fun y hy n hn => ?_⟩
  have hS : WordCut L s z d₀ := wordCut_preserved hs hStart.same
  induction n, hn using Nat.le_induction with
  | base => simpa only [hy.2.2] using hRej.mono hL hStart.red
  | succ n hn ih =>
    obtain ⟨d,hD⟩ := prefix_cut_exists hz hy.1 hy.2.1 n
    have hd : d₀≤d := by
      apply wordCut_monotone_take hD (n := s.length)
      rw [wordPrefix_take y hn,hy.2.2]
      exact hS
    have hDU : WordCut L (wordPrefix y n) (U (d+1)) d :=
      wordCut_preserved hD (fun i hi => wordFusionLimit_preserves U stay _ _ (hi.trans (Nat.lt_succ_self _)))
    have hSub := wordFreeCone_mono (s := wordPrefix y n) hL (hZ (d+1))
    have hN : ¬ wordFreeCone L (wordPrefix y n) (U (d+1))⊆C :=
      fun h => wordRejects_not_accept hz hD ih (hSub.trans h)
    have hY : y∈wordFreeCone L (wordPrefix y n) z := ⟨hy.1,hy.2.1,by simp⟩
    have h := hP d hd (hXSub (d+1) (hd.trans (Nat.le_succ _))) _ hDU hN y (hSub hY)
    have h' : WordRejects L C (wordPrefix y (n+1)) (U (d+1)) := by
      simpa using h
    exact h'.mono hL (hZ (d+1))

def WordOpenOn {A : Type*} (L : ℕ → Finset A) (C : Set (LocatedWordSequence A))
    (x : LocatedWordSequence A) : Prop :=
  ∀ y∈wordFreeCone L [] x, y∈C →
    ∃ n, ∀ z∈wordFreeCone L [] x, wordPrefix z n=wordPrefix y n → z∈C

theorem WordOpenOn.mono {A : Type*} {L : ℕ → Finset A}
    (hL : Monotone L) {C : Set (LocatedWordSequence A)} {x y : LocatedWordSequence A}
    (h : WordOpenOn L C x) (hxy : LocatedWordReduction L x y) : WordOpenOn L C y := by
  intro z hz hC
  let sub := wordFreeCone_mono (s := []) hL hxy
  obtain ⟨n,hn⟩ := h z (sub hz) hC
  exact ⟨n,fun u hu => hn u (sub hu)⟩

def WordRamsey {A : Type*} (L : ℕ → Finset A) (C : Set (LocatedWordSequence A)) : Prop :=
  ∀ x, IsVariableWordSequence x → ∀ s d, WordCut L s x d →
    ∃ y, WordRefinement L d x y ∧
      (wordFreeCone L s y ⊆ C ∨ wordFreeCone L s y ⊆ Cᶜ)

theorem wordRamsey_relative_open {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} {x : LocatedWordSequence A}
    (hx : IsVariableWordSequence x) {s : List (LocatedWord A)} {d : ℕ}
    (hs : WordCut L s x d) (hOpen : WordOpenOn L C x) :
    ∃ y, WordRefinement L d x y ∧
      (wordFreeCone L s y ⊆ C ∨ wordFreeCone L s y ⊆ Cᶜ) := by
  obtain ⟨u,hxu,hD⟩ := exists_deciding_words hL C x hx d
  have hSu := wordCut_preserved hs hxu.same
  rcases hD s d le_rfl hSu with ha | hr
  · exact ⟨u,hxu,Or.inl ha⟩
  · obtain ⟨v,huv,hRej⟩ := exists_rejecting_word_refinement hL hAll u hxu.isVariable s d hSu hD hr
    have hxv := hxu.trans hL huv
    have hO := hOpen.mono hL hxv.red
    refine ⟨v,hxv,Or.inr fun y hy hyC => ?_⟩
    have hyBase : y∈wordFreeCone L [] v := ⟨hy.1,hy.2.1,by simp [wordPrefix]⟩
    obtain ⟨n,hn⟩ := hO y hyBase hyC
    let m := max n s.length
    obtain ⟨d',hd'⟩ := prefix_cut_exists hxv.isVariable hy.1 hy.2.1 m
    have hN := hRej y hy m (le_max_right _ _)
    apply wordRejects_not_accept hxv.isVariable hd' hN
    intro t ht
    have htBase : t∈wordFreeCone L [] v := ⟨ht.1,ht.2.1,by simp [wordPrefix]⟩
    have he : wordPrefix t m = wordPrefix y m := by simpa using ht.2.2
    apply hn t htBase
    have ht' := congrArg (List.take n) he
    have hnm : n≤m := le_max_left _ _
    rw [wordPrefix_take t hnm,wordPrefix_take y hnm] at ht'
    exact ht'

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordOpen

-- BEGIN RETAINED MODULE ComparisonProof.ParametricWordBorel
section


set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem wordPrefix_eq_at {A : Type*} {x y : LocatedWordSequence A} {n i : ℕ}
    (h : wordPrefix x n=wordPrefix y n) (hi : i<n) : x.word i=y.word i := by
  have he := congrArg (·[i]?) h
  simpa only [wordPrefix,List.getElem?_ofFn,dif_pos hi,Option.some.injEq] using he

theorem wordOpenOn_of_isOpen {A : Type*} {L : ℕ → Finset A} {C : Set (LocatedWordSequence A)}
    (hC : IsOpen C) (x : LocatedWordSequence A) : WordOpenOn L C x := by
  classical
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hC
  intro y _ hy
  obtain ⟨S,V,hV,hsub⟩ := isOpen_pi_iff.mp hU y.word hy
  refine ⟨S.sup (·+1),fun z _ he => hsub (fun i hi => ?_)⟩
  rw [wordPrefix_eq_at he ((Nat.lt_succ_self i).trans_le (Finset.le_sup hi))]
  exact (hV i hi).2

theorem wordRamsey_open {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} (hC : IsOpen C) : WordRamsey L C :=
  fun x hx _ _ hs => wordRamsey_relative_open hL hAll hx hs (wordOpenOn_of_isOpen hC x)

theorem WordRamsey.compl {A : Type*} {L : ℕ → Finset A} {C : Set (LocatedWordSequence A)}
    (hC : WordRamsey L C) : WordRamsey L Cᶜ := by
  intro x hx s d hs
  obtain ⟨y,hy,h⟩ := hC x hx s d hs
  exact ⟨y,hy,by simpa only [compl_compl] using h.symm⟩

theorem wordRamsey_read_union {A : Type*} {L : ℕ → Finset A} (hL : Monotone L)
    (C : ℕ → Set (LocatedWordSequence A)) (hC : ∀ i, WordRamsey L (C i))
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) (d₀ : ℕ) :
    ∃ y, WordRefinement L d₀ x y ∧
      ∀ s d, d₀≤d → WordCut L s y d → ∀ i≤d,
        wordFreeCone L s y ⊆ C i ∨ wordFreeCone L s y ⊆ (C i)ᶜ := by
  classical
  let P (d : ℕ) (u : LocatedWordSequence A) := ∀ s, WordCut L s u d →
    ∀ i≤d, wordFreeCone L s u ⊆ C i ∨ wordFreeCone L s u ⊆ (C i)ᶜ
  have hStep (d : ℕ) (_ : d₀≤d) (u : LocatedWordSequence A) (hu : IsVariableWordSequence u) :
      ∃ v, WordRefinement L d u v ∧ P d v := by
    let S := ((finite_wordStems L u d).toFinset).product (Finset.range (d+1))
    let Q (p : List (LocatedWord A) × ℕ) (v : LocatedWordSequence A) := WordCut L p.1 v d →
      wordFreeCone L p.1 v ⊆ C p.2 ∨ wordFreeCone L p.1 v ⊆ (C p.2)ᶜ
    have hMono (p : List (LocatedWord A) × ℕ) {v w : LocatedWordSequence A}
        (hvw : WordRefinement L d v w) (hQ : Q p v) : Q p w := by
      intro hs
      have hp := hQ (wordCut_preserved hs (fun n hn => (hvw.same n hn).symm))
      exact hp.imp ((wordFreeCone_mono hL hvw.red).trans) ((wordFreeCone_mono hL hvw.red).trans)
    obtain ⟨v,huv,hV⟩ := thin_word_cut hL d Q hMono S u hu (by
      intro p _ v huv
      by_cases hs : WordCut L p.1 v d
      · obtain ⟨w,hW,hD⟩ := hC p.2 v huv.isVariable p.1 d hs
        exact ⟨w,hW,fun _ => hD⟩
      · exact ⟨v,WordRefinement.refl L d v huv.isVariable,fun h => (hs h).elim⟩)
    refine ⟨v,huv,fun s hs i hi => hV (s,i)
      (Finset.mem_product.mpr ⟨(finite_wordStems L u d).mem_toFinset.mpr ?_,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩) hs⟩
    rw [wordStems_eq_of_prefix L u v huv.same]
    exact hs.1
  obtain ⟨U,_,hV,hU,hP,hInit⟩ := exists_word_fusion_after P d₀ hStep x hx
  let stay (n i : ℕ) (hi : i<n) := ((hU n).same i hi).symm
  let move (n : ℕ) := (hU n).red
  let y := wordFusionLimit U stay
  have hy : WordRefinement L d₀ x y := by
    rw [← hInit]
    exact ⟨wordFusionLimit_reduces hL U move stay _,wordFusionLimit_variable U stay hV,
      fun i hi => (wordFusionLimit_preserves U stay _ _ hi).symm⟩
  refine ⟨y,hy,fun s d hd hs i hi => ?_⟩
  have hR := wordFusionLimit_reduces hL U move stay (d+1)
  have hCut : WordCut L s (U (d+1)) d := wordCut_preserved hs
    (fun n hn => wordFusionLimit_preserves U stay _ _ (hn.trans (Nat.lt_succ_self _)))
  exact (hP d hd s hCut i hi).imp ((wordFreeCone_mono hL hR).trans) ((wordFreeCone_mono hL hR).trans)

theorem wordRamsey_iUnion {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    (C : ℕ → Set (LocatedWordSequence A)) (hC : ∀ i, WordRamsey L (C i)) :
    WordRamsey L (⋃ i, C i) := by
  intro x hx s d hs
  obtain ⟨y,hy,hRead⟩ := wordRamsey_read_union hL C hC x hx d
  have hO : WordOpenOn L (⋃ i, C i) y := by
    intro z hz hCz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hCz
    let n := max i d
    obtain ⟨e,he⟩ := prefix_cut_exists hy.isVariable hz.1 hz.2.1 (n+1)
    have hLarge := wordCut_read_ge_length hz.2.1 he
    have hN : z∈wordFreeCone L (wordPrefix z (n+1)) y := ⟨hz.1,hz.2.1,by simp⟩
    have hY := hRead (wordPrefix z (n+1)) e (le_trans (le_max_right _ _) hLarge.le)
      he i (le_trans (le_max_left _ _) hLarge.le)
    have hYes := hY.resolve_right fun hn => hn hN hi
    refine ⟨n+1,fun u hu heq => mem_iUnion.mpr ⟨i,hYes ?_⟩⟩
    exact ⟨hu.1,hu.2.1,by simpa using heq⟩
  obtain ⟨z,hZ,hGood⟩ := wordRamsey_relative_open hL hAll hy.isVariable
    (wordCut_preserved hs hy.same) hO
  exact ⟨z,hy.trans hL hZ,hGood⟩

theorem wordRamsey_borel {A : Type*} [Nonempty A] {L : ℕ → Finset A}
    (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    {C : Set (LocatedWordSequence A)} (hC : MeasurableSet C) : WordRamsey L C := by
  induction C,hC using MeasurableSet.induction_on_open with
  | isOpen U hU => exact wordRamsey_open hL hAll hU
  | compl U _ ih => exact ih.compl
  | iUnion U _ _ ih => exact wordRamsey_iUnion hL hAll U ih

theorem locatedWord_borel_homogeneous {A : Type*} [Nonempty A]
    (L : ℕ → Finset A) (hL : Monotone L) (hAll : ∀ a, ∃ n, a∈L n)
    (q : LocatedWordSequence A → Bool) (hq : Measurable q)
    (x : LocatedWordSequence A) (hx : IsVariableWordSequence x) :
    ∃ y : LocatedWordSequence A, LocatedWordReduction L x y ∧ IsVariableWordSequence y ∧
      ∃ b : Bool, ∀ z : LocatedWordSequence A, LocatedWordReduction L y z →
        IsConstantWordSequence z → q z=b := by
  let C := {z | q z=true}
  have hC : MeasurableSet C := hq (measurableSet_singleton true)
  have hc : WordCut L [] x 0 := ⟨nil_wordStems L x,by omega⟩
  obtain ⟨y,hy,hColor⟩ := wordRamsey_borel hL hAll hC x hx [] 0 hc
  refine ⟨y,hy.red,hy.isVariable,?_⟩
  rcases hColor with ha | hb
  · exact ⟨true,fun z hz hc' => ha ⟨hc',hz,by simp [wordPrefix]⟩⟩
  · refine ⟨false,fun z hz hc' => ?_⟩
    have hh := hb (show z∈wordFreeCone L [] y from ⟨hc',hz,by simp [wordPrefix]⟩)
    cases he : q z <;> simp_all [C]

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricWordBorel

-- BEGIN RETAINED MODULE ComparisonProof.ParametricFromWords
section




set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

private def initialLocatedVariables : LocatedWordSequence FiniteCantorLetter where
  word n := FreeMonoid.of (n, none)
  nonempty n := by simp
  ordered n := by simp
  separated i j hij := by simpa [locatedWordBefore] using hij

private theorem initialLocatedVariables_variable : IsVariableWordSequence initialLocatedVariables := by
  intro n
  exact ⟨(n, none), by simp [initialLocatedVariables], rfl⟩

private theorem stripLocatedWords_continuous : Continuous stripLocatedWords := by
  apply continuous_pi
  intro n
  let strip (w : LocatedWord FiniteCantorLetter) : ProjectionWord FiniteCantorLetter :=
    if h : w.toList ≠ [] then ⟨w.toList.map (fun p => p.2.getD default), by simpa using h⟩
    else ⟨[default], by simp⟩
  have hs : Continuous (fun X : LocatedWordSequence FiniteCantorLetter => strip (X.word n)) :=
    (continuous_of_discreteTopology : Continuous strip).comp (continuous_locatedWord_at n)
  refine hs.congr ?_
  intro X
  exact dif_pos (X.nonempty n)

/-- Every infinite coarsening of the word ends and every independent filling of the tracks
occurs as a constant reduction of the same variable-word sequence. -/
private theorem product_box_color (C : Set (Increasing × (ℕ → Cantor)))
    (hC : MeasurableSet C) :
    ∃ (M : Set ℕ) (Q : TagRectangle), M.Infinite ∧
      (RamseyCone M ×ˢ Q.carrier ⊆ C ∨ RamseyCone M ×ˢ Q.carrier ⊆ Cᶜ) := by
  classical
  let read : LocatedWordSequence FiniteCantorLetter → Increasing × (ℕ → Cantor) :=
    fun X => (wordEnds (stripLocatedWords X), namesToTags (stripLocatedWords X))
  have readContinuous : Continuous read := ((wordEnds_continuous FiniteCantorLetter).prodMk
    namesToTags_continuous).comp stripLocatedWords_continuous
  let q : LocatedWordSequence FiniteCantorLetter → Bool := fun X => if read X ∈ C then true else false
  have hq : Measurable q := Measurable.ite (hC.preimage readContinuous.measurable)
    measurable_const measurable_const
  obtain ⟨X, _, hX, b, monochrome⟩ := locatedWord_borel_homogeneous finiteCantorAlphabet
    finiteCantorAlphabet_mono finiteCantorAlphabet_exhausts q hq initialLocatedVariables
    initialLocatedVariables_variable
  let M := range (wordEnds (locatedTemplate X)).val
  let Q := tagsOfVariableWords X hX
  have color (z : Increasing × (ℕ → Cantor)) (hz : z ∈ RamseyCone M ×ˢ Q.carrier) :
      (if z ∈ C then true else false) = b := by
    choose r hr using hz.2
    obtain ⟨Y, hYX, hY, hFirst, hSecond⟩ := locatedWord_rectangle_covered X hX z.1 hz.1 r
    have eq : read Y = z := Prod.ext hFirst (hSecond.trans (funext hr))
    simpa only [q, eq] using monochrome Y hYX hY
  refine ⟨M, Q, infinite_range_increasing _, ?_⟩
  cases b with
  | false =>
    right
    intro z hz
    by_contra h
    have hzC : z ∈ C := not_not.mp h
    simpa [hzC] using color z hz
  | true =>
    left
    intro z hz
    by_contra h
    simpa [h] using color z hz

theorem parametricHomogeneity : ParametricHomogeneity := by
  classical
  intro C hC s L hL hAbove P
  let g := (enumerateIncreasing L hL).val
  let lift : Increasing × (ℕ → Cantor) → Increasing × (ℕ → Cantor) :=
    fun z => (liftRamseyStem s L hL hAbove z.1, fun i => P.embed i (z.2 i))
  have hlift : Continuous lift := by
    apply Continuous.prodMk ((liftRamseyStem_continuous s L hL hAbove).comp continuous_fst)
    apply continuous_pi
    intro i
    exact (P.embedding i).continuous.comp ((continuous_apply i).comp continuous_snd)
  obtain ⟨M, Q, hM, hom⟩ := product_box_color (lift ⁻¹' C) (hC.preimage hlift.measurable)
  let R : TagRectangle := ⟨fun i => P.embed i ∘ Q.embed i, fun i => (P.embedding i).comp (Q.embedding i)⟩
  refine ⟨g '' M, R, ?_, hM.image (enumerateIncreasing L hL).property.injective.injOn, ?_, ?_⟩
  · exact (image_subset_range g M).trans (range_enumerateIncreasing L hL).le
  · rintro i _ ⟨a, rfl⟩
    exact ⟨Q.embed i a, rfl⟩
  · have covered (z : Increasing × (ℕ → Cantor)) (hz : z ∈ ramseyNeighborhood s (g '' M) ×ˢ R.carrier) :
        ∃ p ∈ RamseyCone M ×ˢ Q.carrier, lift p = z := by
      obtain ⟨a, ha, hA⟩ := liftRamseyStem_surj s hL hAbove hz.1
      choose r hr using hz.2
      exact ⟨(a, fun i => Q.embed i (r i)), ⟨ha, fun i => ⟨r i, rfl⟩⟩, Prod.ext hA (funext hr)⟩
    rcases hom with hom | hom
    · exact Or.inl (fun z hz => by obtain ⟨p, hp, rfl⟩ := covered z hz; exact hom hp)
    · exact Or.inr (fun z hz => by obtain ⟨p, hp, rfl⟩ := covered z hz; exact hom hp)

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricFromWords

-- BEGIN RETAINED MODULE ComparisonProof.RayTables
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons









theorem exists_continuous_cantorArrayCode (I : Type*) [Countable I] :
    ∃ code : (I → Cantor) → Cantor, Continuous code ∧ Function.Injective code := by
  classical
  letI : Encodable (I × ℕ) := Encodable.ofCountable (I × ℕ)
  let code (x : I → Cantor) (n : ℕ) :=
    ((Encodable.decode n : Option (I × ℕ)).map (fun p => x p.1 p.2)).getD false
  refine ⟨code, ?_, ?_⟩
  · apply continuous_pi
    intro n
    cases he : (Encodable.decode n : Option (I × ℕ)) with
    | none => simpa [code, he] using (continuous_const : Continuous (fun _ : I → Cantor => false))
    | some p => simpa [code, he] using (continuous_apply p.2).comp (continuous_apply p.1)
  · intro x y h
    funext i j
    have he := congrFun h (Encodable.encode (i, j))
    simpa [code, Encodable.encodek] using he

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.RayTables

-- BEGIN RETAINED MODULE ComparisonProof.CountableSelection
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem measurableSet_countable_choice_test {X I : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {chooseIndex : X → I} (hIndex : Measurable chooseIndex) {P : I → X → Prop}
    (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | P (chooseIndex x) x} := by
  have eq : {x | P (chooseIndex x) x} = ⋃ i, (chooseIndex ⁻¹' {i}) ∩ {x | P i x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨_, rfl, hx⟩, fun ⟨_, h, hp⟩ => h.symm ▸ hp⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => ((MeasurableSet.singleton i).preimage hIndex).inter (hP i)



theorem measurable_countable_eval {X I A : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace A] {f : X → I → A} {index : X → I}
    (hf : Measurable f) (hi : Measurable index) : Measurable fun x => f x (index x) := by
  intro s hs
  exact measurableSet_countable_choice_test hi
    (fun i => ((measurable_pi_apply i).comp hf) hs)

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.CountableSelection

-- BEGIN RETAINED MODULE ComparisonProof.TaggedTester
section





set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev TesterTags := ℕ → Cantor

def tagLetter (p : ℕ × Cantor) (n : ℕ) : Bool :=
  if n < p.1 then false else if n = p.1 then true else p.2 (n - (p.1 + 1))

theorem tagLetter_injective : Function.Injective tagLetter := by
  intro x y h
  have hm : x.1 = y.1 := by
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · have he := congrFun h x.1
      simp [tagLetter, hlt] at he
    · exact heq
    · have he := congrFun h y.1
      simp [tagLetter, hgt, Nat.ne_of_gt hgt |>.symm] at he
  apply Prod.ext hm
  funext n
  have he := congrFun h (x.1 + (n + 1))
  have hlt : ¬ x.1 + (n + 1) < x.1 := by omega
  have hne : x.1 + (n + 1) ≠ x.1 := by omega
  simp only [tagLetter, ← hm, if_neg hlt, if_neg hne,
    show x.1 + (n + 1) - (x.1 + 1) = n by omega] at he
  exact he

theorem tagLetter_continuous : Continuous tagLetter := by
  letI : DiscreteTopology ℕ := inferInstance
  apply continuous_pi
  intro n
  apply continuous_prod_of_discrete_left.mpr
  intro m
  by_cases hc : n < m
  · simpa [tagLetter, hc] using (continuous_const : Continuous (fun _ : Cantor => false))
  by_cases he : n = m
  · simpa [tagLetter, hc, he] using (continuous_const : Continuous (fun _ : Cantor => true))
  simpa [tagLetter, hc, he] using (continuous_apply (n - (m + 1)) : Continuous (fun x : Cantor => x _))

def taggedName {k : ℕ} (x : TesterSpace k × TesterTags) (a : Quadrant (k + 1)) : Fin k → Cantor :=
  fun j => x.2 ((slideName x.1 a).2 j)

noncomputable def taggedTesterEncoding {k : ℕ} (combine : (Fin k → Cantor) → Cantor)
    (x : TesterSpace k × TesterTags) (a : Quadrant (k + 1)) : Cantor :=
  tagLetter (testerEncoding x.1 a, combine (taggedName x a))

theorem taggedTesterEncoding_continuous {k : ℕ} {combine : (Fin k → Cantor) → Cantor}
    (hc : Continuous combine) : Continuous (taggedTesterEncoding combine) := by
  apply continuous_pi
  intro a
  apply tagLetter_continuous.comp
  apply Continuous.prodMk ((continuous_apply a).comp (continuous_testerEncoding.comp continuous_fst))
  apply hc.comp
  apply continuous_pi
  intro j
  have ev : Continuous (fun p : ℕ × TesterTags => p.2 p.1) :=
    continuous_prod_of_discrete_left.mpr fun m => continuous_apply m
  have he : Continuous (fun p : TesterSpace k × TesterTags => (slideName p.1 a).2 j) :=
    ((continuous_apply (siteIndex (slideCoordinate j a))).comp continuous_subtype_val).comp
      ((continuous_apply j).comp continuous_fst)
  change Continuous (fun p : TesterSpace k × TesterTags => p.2 ((slideName p.1 a).2 j))
  exact ev.comp (he.prodMk continuous_snd)

theorem taggedTesterEncoding_measurable {k : ℕ} {combine : (Fin k → Cantor) → Cantor}
    (hc : Continuous combine) : Measurable (taggedTesterEncoding combine) := by
  apply measurable_pi_lambda
  intro a
  apply tagLetter_continuous.measurable.comp
  apply Measurable.prodMk ((measurable_pi_apply a).comp (measurable_testerEncoding.comp measurable_fst))
  apply hc.measurable.comp
  apply measurable_pi_lambda
  intro j
  have hLetter : Measurable (fun p : TesterSpace k × TesterTags => (slideName p.1 a).2 j) :=
    ((measurable_pi_apply (siteIndex (slideCoordinate j a))).comp measurable_subtype_coe).comp
      ((measurable_pi_apply j).comp measurable_fst)
  change Measurable (fun p : TesterSpace k × TesterTags => p.2 ((slideName p.1 a).2 j))
  exact measurable_countable_eval (f := Prod.snd) measurable_snd hLetter

def TaggedCropEq {k : ℕ} (x y : TesterSpace k × TesterTags) (a b : Quadrant (k + 1)) : Prop :=
  slideGrade a = slideGrade b ∧ testerShift a x.1 = testerShift b y.1 ∧
    ∀ v, taggedName x (v + a) = taggedName y (v + b)

def TaggedTesterRel (k : ℕ) (x y : TesterSpace k × TesterTags) : Prop := ∃ a b, TaggedCropEq x y a b

theorem taggedTesterEncoding_iff {k : ℕ} {combine : (Fin k → Cantor) → Cantor}
    (hc : Function.Injective combine) (x y : TesterSpace k × TesterTags) :
    TaggedTesterRel k x y ↔ ShiftRel (k + 1) Cantor
      (taggedTesterEncoding combine x) (taggedTesterEncoding combine y) := by
  constructor
  · rintro ⟨a, b, hg, hshift, ht⟩
    refine ⟨a, b, funext fun v => ?_⟩
    change tagLetter (testerEncoding x.1 (v + a), combine (taggedName x (v + a))) =
      tagLetter (testerEncoding y.1 (v + b), combine (taggedName y (v + b)))
    have name : slideName x.1 (v + a) = slideName y.1 (v + b) := by
      apply Prod.ext
      · change slideGrade (v + a) = slideGrade (v + b)
        simp only [slideGrade_add, hg]
      · rw [slideName_observation_add, slideName_observation_add, hshift]
    simp only [testerEncoding, name, ht]
  · rintro ⟨a, b, eq⟩
    have hpair (v : Quadrant (k + 1)) :
        (testerEncoding x.1 (v + a), combine (taggedName x (v + a))) =
        (testerEncoding y.1 (v + b), combine (taggedName y (v + b))) :=
      tagLetter_injective (congrFun eq v)
    have he (v : Quadrant (k + 1)) : slideName x.1 (v + a) = slideName y.1 (v + b) :=
      Encodable.encode_injective (congrArg Prod.fst (hpair v))
    refine ⟨a, b, ?_, ?_, fun v => hc (congrArg Prod.snd (hpair v))⟩
    · simpa [slideName] using congrArg Prod.fst (he 0)
    · apply slideName_observation_injective
      funext v
      change (slideName (testerShift a x.1) v).2 = (slideName (testerShift b y.1) v).2
      rw [← slideName_observation_add, ← slideName_observation_add]
      exact congrArg Prod.snd (he v)



end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.TaggedTester

-- BEGIN RETAINED MODULE ComparisonProof.SlidesPackedBoxes
section


set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

def markedWidth {k : ℕ} (marked : Option (Fin k)) (n : ℕ) (j : Fin k) : ℕ :=
  n+1 + if marked = some j then 1 else 0

abbrev PackedSlideBox {k : ℕ} (I : SlideAlphabets k) (marked : Option (Fin k)) :=
  ∀ n : ℕ, ∀ j : Fin k, IncreasingWord (I n j) (markedWidth marked n j)

theorem increasingWord_finite (A : Finset ℕ) (r : ℕ) : Finite (IncreasingWord A r) := by
  let f (w : IncreasingWord A r) (j : Fin r) : A := ⟨w.val j,w.property.2 j⟩
  refine Finite.of_injective f ?_
  intro u w h
  apply Subtype.ext
  funext j
  exact congrArg Subtype.val (congrFun h j)

theorem slot_mem_of_words {k : ℕ} (hk : 0 < k) (I : SlideAlphabets k)
    (marked : Option (Fin k)) (w : PackedSlideBox I marked) (p : ℕ)
    (i : Fin (slideSlotWidth hk marked p)) :
    (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).val i ∈ I (p/k) ⟨p%k,Nat.mod_lt _ hk⟩ :=
  (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).property.2 i

theorem slot_order_of_words {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k)) (w : PackedSlideBox I marked)
    (p q : ℕ) (hpq : p<q) (i : Fin (slideSlotWidth hk marked p))
    (j : Fin (slideSlotWidth hk marked q)) :
    (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).val i < (w (q/k) ⟨q%k,Nat.mod_lt _ hk⟩).val j := by
  let u : Fin k := ⟨p%k,Nat.mod_lt _ hk⟩
  let v : Fin k := ⟨q%k,Nat.mod_lt _ hk⟩
  have hu : slideSlot (p/k) u = p := slideSlot_equiv hk p
  have hv : slideSlot (q/k) v = q := slideSlot_equiv hk q
  have hslots : slideSlot (p/k) u < slideSlot (q/k) v := by rwa [hu,hv]
  exact hI.2 (p/k) (q/k) u v (slideSlot_lt_iff.mp hslots)
    _ (slot_mem_of_words hk I marked w p i) _ (slot_mem_of_words hk I marked w q j)

/-- Concatenate the chosen words into one increasing stream, in shell order. -/
noncomputable def streamOfPackedBox {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) : Increasing :=
  packedIncreasing (width := slideSlotWidth hk marked) (hwidth := slideSlotWidth_pos hk marked)
    (fun p => (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).val)
    (fun p => (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).property.1)
    (fun p q h => slot_order_of_words hk hI marked w p q h)

theorem continuous_streamOfPackedBox {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k)) :
    Continuous (streamOfPackedBox hk hI marked) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro p
  let n := packedBlock (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  let q := packedColumn (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  change Continuous (fun w : PackedSlideBox I marked =>
    (w (n/k) ⟨n%k,Nat.mod_lt _ hk⟩).val q)
  exact ((continuous_apply q).comp continuous_subtype_val).comp
    ((continuous_apply _).comp (continuous_apply _))

theorem streamOfPackedBox_mem {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) {L : Set ℕ} (hL : ∀ n j, (I n j : Set ℕ) ⊆ L) :
    streamOfPackedBox hk hI marked w ∈ RamseyCone L := by
  rintro _ ⟨p,rfl⟩
  let n := packedBlock (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  let j : Fin k := ⟨n%k,Nat.mod_lt _ hk⟩
  let q := packedColumn (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) p
  exact hL (n/k) j ((w (n/k) j).property.2 q)

theorem streamOfPackedBox_val_at {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) (n : ℕ) (j : Fin k)
    (i : Fin (markedWidth marked n j)) :
    (streamOfPackedBox hk hI marked w).val
      (packedStart (slideSlotWidth hk marked) (slideSlot n j) + i.val) =
    (w n j).val i := by
  let q : Fin (slideSlotWidth hk marked (slideSlot n j)) :=
    Fin.cast (slideSlotWidth_at hk marked n j).symm i
  let v (p : ℕ) : Fin (slideSlotWidth hk marked p) → ℕ :=
    (w (p/k) ⟨p%k,Nat.mod_lt _ hk⟩).val
  change packedValue (slideSlotWidth hk marked) (slideSlotWidth_pos hk marked) v
    (packedStart (slideSlotWidth hk marked) (slideSlot n j) + q.val) = _
  rw [packedValue_at v (slideSlot n j) q]
  unfold v
  have read_independent (m : ℕ) (j' : Fin k) (q' : Fin (markedWidth marked m j'))
      (hm : m = n) (hj' : j' = j) (he : q'.val = i.val) :
      (w m j').val q' = (w n j).val i := by
    subst m
    subst j'
    exact congrArg (w n j).val (Fin.ext he)
  exact read_independent _ _ q (slideSlot_div n j) (Fin.ext (slideSlot_mod n j)) rfl

theorem read_streamOfPackedBox {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (marked : Option (Fin k))
    (w : PackedSlideBox I marked) (second : Bool) (n : ℕ) (j : Fin k) (i : Fin (n+1)) :
    shellWord (readPackedTester hk marked second (streamOfPackedBox hk hI marked w) j) n i =
      (w n j).val ⟨i.val + (if marked = some j ∧ second = true then 1 else 0), by
        exact (readPackedWord_rank_lt hk marked second n j i).trans_le
          ((slideSlotWidth_at hk marked n j).le)⟩ := by
  rw [readPackedTester_shell]
  unfold readPackedWord
  rw [Nat.add_assoc]
  exact streamOfPackedBox_val_at hk hI marked w n j
    ⟨i.val + (if marked = some j ∧ second = true then 1 else 0), by
      exact (readPackedWord_rank_lt hk marked second n j i).trans_le
        ((slideSlotWidth_at hk marked n j).le)⟩











end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesPackedBoxes

-- BEGIN RETAINED MODULE ComparisonProof.SlidesSelection
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons



/-- Thin a reservoir at each shell, and put all of the next shell's
alphabets in the thinned reservoir. -/
theorem selectSlideAlphabets {k : ℕ} {L : Set ℕ} (hL : L.Infinite) (b : ℕ → ℕ)
    (P : ℕ → Finset ℕ → Set ℕ → Prop)
    (hThin : ∀ n (s : RamseyStage L), ∃ R ⊆ s.pool, R.Infinite ∧ P n s.stem R) :
    ∃ I : SlideAlphabets k, orderedSlideAlphabets I b ∧ (∀ n j, (I n j : Set ℕ) ⊆ L) ∧
      ∀ n, ∃ (stem : Finset ℕ) (pool : Set ℕ), P n stem pool ∧
        (∀ m < n, ∀ j, I m j ⊆ stem) ∧
        (∀ m ≥ n, ∀ j, (I m j : Set ℕ) ⊆ pool) := by
  classical
  let R (n : ℕ) (s : RamseyStage L) := (hThin n s).choose
  have hR (n : ℕ) (s : RamseyStage L) :
      R n s ⊆ s.pool ∧ (R n s).Infinite ∧ P n s.stem (R n s) := (hThin n s).choose_spec
  let width (n : ℕ) : ℕ := 2 * b n + 1
  let word (n : ℕ) (s : RamseyStage L) := enumerateIncreasing (R n s) (hR n s).2.1
  have word_mem (n : ℕ) (s : RamseyStage L) (i : ℕ) : (word n s).val i ∈ R n s := by
    rw [← range_enumerateIncreasing (R n s) (hR n s).2.1]
    exact mem_range_self _
  let pick (n : ℕ) (s : RamseyStage L) (j : Fin k) :=
    (Finset.univ : Finset (Fin (width n))).image (fun a => (word n s).val (j.val * width n + a.val))
  have pick_mem (n : ℕ) (s : RamseyStage L) (j : Fin k) {x : ℕ} (hx : x ∈ pick n s j) :
      x ∈ R n s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact word_mem n s _
  have pick_card (n : ℕ) (s : RamseyStage L) (j : Fin k) : (pick n s j).card = width n := by
    change ((Finset.univ : Finset (Fin (width n))).image
      (fun a => (word n s).val (j.val * width n + a.val))).card = _
    rw [Finset.card_image_of_injective]
    · simp
    · intro i t h
      apply Fin.ext
      have h' := (word n s).property.injective h
      omega
  have pick_order (n : ℕ) (s : RamseyStage L) (i j : Fin k) (hij : i < j) :
      ∀ x ∈ pick n s i, ∀ y ∈ pick n s j, x < y := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    apply (word n s).property
    have hi : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    have hinc := Nat.mul_le_mul_right (width n) hi
    rw [Nat.add_mul,one_mul] at hinc
    have ha := a.isLt
    omega
  let nextStem (n : ℕ) (s : RamseyStage L) := s.stem ∪ Finset.univ.biUnion (pick n s)
  let next (n : ℕ) (s : RamseyStage L) : RamseyStage L :=
    { stem := nextStem n s
      pool := R n s ∩ Ioi ((nextStem n s).sup id)
      subset_base := inter_subset_left.trans ((hR n s).1.trans s.subset_base)
      infinite_pool := tail_infinite (hR n s).2.1 _
      stem_below := by
        intro x hx y hy
        exact (Finset.le_sup (f := id) hx).trans_lt hy.2 }
  let initial : RamseyStage L :=
    { stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL, stem_below := by
        intro _ h
        simp at h }
  let S : ℕ → RamseyStage L := Nat.rec initial next
  let I : SlideAlphabets k := fun n => pick n (S n)
  have hPool : Antitone (fun n => (S n).pool) :=
    antitone_nat_of_succ_le fun n => inter_subset_left.trans (hR n (S n)).1
  have hStem : Monotone (fun n => (S n).stem) :=
    monotone_nat_of_le_succ fun n => Finset.subset_union_left
  have hPickStem (n : ℕ) (j : Fin k) : I n j ⊆ (S (n+1)).stem := by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)
  have hPickPool (n : ℕ) (j : Fin k) : (I n j : Set ℕ) ⊆ (S n).pool :=
    fun x hx => (hR n (S n)).1 (pick_mem n (S n) j hx)
  refine ⟨I,⟨fun n j => pick_card n (S n) j,?_⟩,
    fun n j => (hPickPool n j).trans (S n).subset_base, ?_⟩
  · intro n m i j h x hx y hy
    rcases h with hnm | ⟨rfl,hij⟩
    · exact (S m).stem_below x (hStem (Nat.succ_le_of_lt hnm) (hPickStem n i hx))
        y (hPickPool m j hy)
    · exact pick_order n (S n) i j hij x hx y hy
  · intro n
    refine ⟨(S n).stem,R n (S n),(hR n (S n)).2.2,
      fun m hm j => (hPickStem m j).trans (hStem (Nat.succ_le_of_lt hm)),?_⟩
    intro m hm j
    by_cases hnm : m=n
    · subst m
      exact fun _ hx => pick_mem n (S n) j hx
    · have hs : n+1 ≤ m := by omega
      exact (hPickPool m j).trans ((hPool hs).trans inter_subset_left)



end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesSelection

-- BEGIN RETAINED MODULE ComparisonProof.SlidesCropMeasurable
section



set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem borel_choose_cropWitness {X A : Type*} {D : ℕ} [MeasurableSpace X] [MeasurableSpace A]
    (g₁ g₂ : X → Quadrant D → A) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (code : A → Cantor) (hc : Measurable code) (hci : Function.Injective code)
    (hRelated : ∀ x, ShiftRel D A (g₁ x) (g₂ x)) :
    ∃ (e : ℕ → Quadrant D × Quadrant D) (w : X → ℕ), Measurable w ∧
      ∀ x, forward (e (w x)).1 (g₁ x) = forward (e (w x)).2 (g₂ x) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (Quadrant D × Quadrant D)
  let W (x : X) (n : ℕ) : Prop := forward (e n).1 (g₁ x) = forward (e n).2 (g₂ x)
  have hW (x : X) : ∃ n, W x n := by
    obtain ⟨a,b,hab⟩ := hRelated x
    obtain ⟨n,hn⟩ := he (a,b)
    exact ⟨n,by simpa [W,hn] using hab⟩
  have hmeas (n : ℕ) : MeasurableSet {x | W x n} := by
    have hEq : {x | W x n} =
        ⋂ (v : Quadrant D) (p : ℕ),
          {x | code (g₁ x (v+(e n).1)) p = code (g₂ x (v+(e n).2)) p} := by
      ext x
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h v p
        exact congrArg (fun a => code a p) (congrFun h v)
      · intro h
        funext v
        apply hci
        funext p
        exact h v p
    rw [hEq]
    apply MeasurableSet.iInter
    intro v
    apply MeasurableSet.iInter
    intro p
    exact measurableSet_eq_fun
      ((measurable_pi_apply p).comp (hc.comp ((measurable_pi_apply _).comp hg₁)))
      ((measurable_pi_apply p).comp (hc.comp ((measurable_pi_apply _).comp hg₂)))
  exact ⟨e,fun x => Nat.find (hW x),measurable_find hW hmeas,fun x => Nat.find_spec (hW x)⟩







theorem bounded_continuous_nat_range {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℕ} (hf : Continuous f) :
    ∃ M, ∀ x, f x ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_range hf).bddAbove
  exact ⟨M,fun x => hM (mem_range_self x)⟩



end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesCropMeasurable

-- BEGIN RETAINED MODULE ComparisonProof.TaggedCropReading
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem taggedCommonFuture_sameTags {k : ℕ} (x y : TesterSpace k) (r : TesterTags)
    (h : TesterRel k x y) : TaggedTesterRel k (x, r) (y, r) := by
  obtain ⟨a, b, gr, he⟩ := h
  refine ⟨a, b, gr, he, ?_⟩
  intro v
  funext j
  have e : (slideName x (v + a)).2 = (slideName y (v + b)).2 := by
    rw [slideName_observation_add, slideName_observation_add, he]
  exact congrArg r (congrFun e j)

noncomputable def taggedPackedOutput {k D : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (side : Bool)
    (combine : (Fin k → Cantor) → Cantor) (f : (Quadrant (k + 1) → Cantor) → Quadrant D → ℕ)
    (p : Increasing × TesterTags) : Quadrant D → ℕ :=
  f (taggedTesterEncoding combine (readPackedTester hk marked side p.1, p.2))

theorem taggedPackedOutput_measurable {k D : ℕ} (hk : 0 < k) (marked : Option (Fin k)) (side : Bool)
    {combine : (Fin k → Cantor) → Cantor} (hc : Continuous combine)
    {f : (Quadrant (k + 1) → Cantor) → Quadrant D → ℕ} (hf : Measurable f) :
    Measurable (taggedPackedOutput hk marked side combine f) :=
  hf.comp ((taggedTesterEncoding_measurable hc).comp
    (((measurable_readPackedTester hk marked side).comp measurable_fst).prodMk measurable_snd))

theorem exists_taggedPackedCropWitness {k D : ℕ} (hk : 0 < k) (j : Fin k)
    {combine : (Fin k → Cantor) → Cantor} (hc : Continuous combine) (hi : Function.Injective combine)
    {f : (Quadrant (k + 1) → Cantor) → Quadrant D → ℕ} (hf : Measurable f)
    (hom : ∀ x y, ShiftRel (k + 1) Cantor x y → ShiftRel D ℕ (f x) (f y)) :
    ∃ (e : ℕ → Quadrant D × Quadrant D) (w : Increasing × TesterTags → ℕ), Measurable w ∧
      ∀ p, forward (e (w p)).1 (taggedPackedOutput hk (.some j) false combine f p) =
        forward (e (w p)).2 (taggedPackedOutput hk (.some j) true combine f p) := by
  let code (n : ℕ) : Cantor := fun i => decide (n = i)
  have inj : Function.Injective code := by
    intro n m h
    simpa [code, eq_comm] using congrFun h n
  apply borel_choose_cropWitness _ _ (taggedPackedOutput_measurable hk _ _ hc hf)
    (taggedPackedOutput_measurable hk _ _ hc hf) code (measurable_of_countable _) inj
  intro p
  apply hom
  exact (taggedTesterEncoding_iff hi _ _).mp (taggedCommonFuture_sameTags _ _ p.2
    (positiveSlide_testerRel (readPackedTester_slide hk j p.1)))

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.TaggedCropReading

-- BEGIN RETAINED MODULE ComparisonProof.SlidesWords
section


set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem copies_eq_replicate_flatten (s : List Bool) (n : ℕ) :
    copies s n = (List.replicate n s).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies, List.replicate_succ, ih]

theorem slideSignsFrom_succ (p n : ℕ) :
    slideSignsFrom p (n + 1) = extendSigns (slideSignsFrom p n) (p+n+2) := by
  simp only [slideSignsFrom, extendSigns, copies_eq_replicate_flatten]
  rfl

theorem slideSigns_eq_start (p : ℕ) : slideSigns p p = [true] := by
  simp [slideSigns, slideSignsFrom]

theorem slideSigns_succ {p l : ℕ} (h : p ≤ l) :
    slideSigns p (l + 1) = extendSigns (slideSigns p l) (l + 2) := by
  unfold slideSigns
  rw [show l+1-p = (l-p)+1 by omega, slideSignsFrom_succ]
  rw [show p+(l-p)+2 = l+2 by omega]

theorem total_slideSignsFrom (p n : ℕ) : total (slideSignsFrom p n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slideSignsFrom_succ, total_extendSigns _ _ ih]

theorem total_slideSigns (p l : ℕ) : total (slideSigns p l) = 1 :=
  total_slideSignsFrom p (l-p)



theorem slidePeak_zero : slidePeak 0 = 1 := by simp [slidePeak]

theorem slidePeak_succ (n : ℕ) : slidePeak (n+1) = slidePeak n + (n+2) := by
  simp [slidePeak, Fin.sum_univ_castSucc, Nat.add_assoc]

theorem slidePeak_monotone : Monotone slidePeak :=
  monotone_nat_of_le_succ fun n => by rw [slidePeak_succ]; omega

theorem length_copies (s : List Bool) (n : ℕ) : (copies s n).length = n * s.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem slideLength_monotone : Monotone slideLength := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [slideLength, slideSigns_succ (Nat.zero_le n), extendSigns,
    List.length_append, length_copies, inverse, List.length_map, List.length_reverse]
  exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)

theorem total_take_append_add (s t : List Bool) {m : ℕ} (h : s.length ≤ m) :
    total ((s ++ t).take m) = total s + total (t.take (m - s.length)) := by
  rw [List.take_append, List.take_of_length_le h, total_append]

theorem prefix_inverse_control (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (m : ℕ) :
    -1 ≤ total ((inverse s).take m) ∧ total ((inverse s).take m) ≤ H - 1 := by
  have he : (inverse s).take m = inverse (s.drop (s.length - m)) := by
    simp only [inverse]
    rw [← List.map_take, List.take_reverse]
  rw [he,total_inverse]
  have hsplit := total_append (s.take (s.length-m)) (s.drop (s.length-m))
  rw [List.take_append_drop, hs] at hsplit
  obtain ⟨hlo,hhi⟩ := hbound (s.length-m)
  omega

theorem prefix_copies_forward (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 ≤ total ((copies s n).take m) ∧ total ((copies s n).take m) ≤ H + n - 1 := by
  have hH : 1 ≤ H := by simpa [hs] using (hbound s.length).2
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction n generalizing m with
  | zero =>
      simpa [copies] using hbound m
  | succ n ih =>
      change 0 ≤ total ((s ++ copies s (n+1)).take m) ∧
        total ((s ++ copies s (n+1)).take m) ≤ _
      by_cases hm : m ≤ s.length
      · rw [List.take_append_of_le_length hm]
        obtain ⟨hlo,hhi⟩ := hbound m
        simp only [Nat.cast_succ]
        omega
      · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm),hs]
        obtain ⟨hlo,hhi⟩ := ih (m - s.length) (Nat.succ_pos _)
        change 0 ≤ 1 + total ((copies s n.succ).take (m-s.length)) ∧
          1 + total ((copies s n.succ).take (m-s.length)) ≤ _
        simp only [Nat.cast_succ] at *
        omega

theorem prefix_copies_inverse (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (n m : ℕ) :
    -(n : ℤ) ≤ total ((copies (inverse s) n).take m) ∧
      total ((copies (inverse s) n).take m) ≤ H - 1 := by
  have hH : 1 ≤ H := by simpa [hs] using (hbound s.length).2
  induction n generalizing m with
  | zero => simp [copies, total]; omega
  | succ n ih =>
      change _ ≤ total ((inverse s ++ copies (inverse s) n).take m) ∧
        total ((inverse s ++ copies (inverse s) n).take m) ≤ _
      by_cases hm : m ≤ (inverse s).length
      · rw [List.take_append_of_le_length hm]
        obtain ⟨hlo,hhi⟩ := prefix_inverse_control s hs hbound m
        simp only [Nat.cast_succ]
        omega
      · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm), total_inverse, hs]
        obtain ⟨hlo,hhi⟩ := ih (m - (inverse s).length)
        simp only [Nat.cast_succ]
        omega

theorem prefix_extendSigns (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (r m : ℕ) :
    0 ≤ total ((extendSigns s r).take m) ∧
      total ((extendSigns s r).take m) ≤ H + r := by
  unfold extendSigns
  by_cases hm : m ≤ (copies s (r+1)).length
  · rw [List.take_append_of_le_length hm]
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hbound (Nat.succ_pos r) m
    refine ⟨hlo,?_⟩
    change total ((copies s r.succ).take m) ≤ H + (r : ℤ)
    push_cast at hhi
    omega
  · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm), total_copies, hs, mul_one]
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hbound r
      (m - (copies s (r+1)).length)
    push_cast
    omega

theorem prefix_slideSigns {p l : ℕ} (h : p ≤ l) (m : ℕ) :
    0 ≤ total ((slideSigns p l).take m) ∧
      total ((slideSigns p l).take m) ≤ (slidePeak l : ℤ) := by
  induction l, h using Nat.le_induction generalizing m with
  | base =>
      rw [slideSigns_eq_start p]
      cases m with
      | zero => simp [total]
      | succ m =>
          have hp := slidePeak_monotone (Nat.zero_le p)
          rw [slidePeak_zero] at hp
          simp [total, step]
          exact_mod_cast hp
  | succ l hlo ih =>
      rw [slideSigns_succ hlo, slidePeak_succ]
      push_cast
      exact prefix_extendSigns _ (total_slideSigns p l) ih (l+2) m

theorem total_take_abs_le_length (s : List Bool) (m : ℕ) :
    (total (s.take m)).natAbs ≤ s.length := by
  have hSum (t : List Bool) : (total t).natAbs ≤ t.length := by
    induction t with
    | nil => rfl
    | cons b t ih =>
        have htriangle := Int.natAbs_add_le (step b) (total t)
        have hstep : (step b).natAbs = 1 := by cases b <;> rfl
        change (step b + total t).natAbs ≤ t.length+1
        omega
  exact (hSum _).trans (by simp [List.length_take])

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesWords

-- BEGIN RETAINED MODULE ComparisonProof.SlidesRankWindow
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

/-- A window in an integer-indexed rank labelling fits inside the alphabet. -/
def RankWindowBounds (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ i : Fin r, 0 ≤ F (p + i.val) ∧ (F (p + i.val)).toNat < I.card

def rankWindow (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) : IncreasingWord I r :=
  ⟨fun i => rankLetter I ⟨(F (p + i.val)).toNat,(hI i).2⟩,
    fun i j hij => rankLetter_strictMono I <| by
      change (F (p + i.val)).toNat < (F (p + j.val)).toNat
      have hlt := hF (show p + (i.val : ℤ) < p + (j.val : ℤ) from by
        have hi : i.val < j.val := hij
        omega)
      have hi := (hI i).1
      omega,
    fun i => rankLetter_mem _ _⟩

theorem rankWindow_rank (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) (q : Fin r) :
    alphabetRank I (rankWindow I r F hF p hI |>.val q) = (F (p + q.val)).toNat := by
  exact alphabetRank_rankLetter _ _

theorem rankWindow_ext {I : Finset ℕ} {r : ℕ} {F G : ℤ → ℤ} {hF : StrictMono F}
    {hG : StrictMono G} {p q : ℤ} {hI : RankWindowBounds I r F p}
    {hJ : RankWindowBounds I r G q}
    (h : ∀ a : Fin r, F (p + a.val) = G (q + a.val)) :
    rankWindow I r F hF p hI = rankWindow I r G hG q hJ := by
  apply Subtype.ext
  funext a
  apply congrArg (rankLetter I)
  apply Fin.ext
  exact congrArg Int.toNat (h a)

theorem rankWindow_overlap {I : Finset ℕ} {r : ℕ} {F : ℤ → ℤ} (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) (hJ : RankWindowBounds I r F (p+1)) :
    Overlap (rankWindow I r F hF p hI) (rankWindow I r F hF (p+1) hJ) := by
  constructor
  · intro i j hij
    apply congrArg (rankLetter I)
    apply Fin.ext
    exact congrArg (fun x : ℤ => (F x).toNat) (by omega)
  · intro i _
    apply rankLetter_strictMono I
    change (F (p + i.val)).toNat < (F (p + 1 + i.val)).toNat
    have hlt := hF (show p + (i.val : ℤ) < p+1+i.val from by omega)
    have hi := (hI i).1
    omega

theorem rankWindowWalk (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F)
    (s : List Bool) (p : ℤ) (h : ∀ n, RankWindowBounds I r F (p + total (s.take n))) :
    Walk Overlap s
      (rankWindow I r F hF p (by simpa [total] using h 0))
      (rankWindow I r F hF (p+total s) (by simpa using h s.length)) := by
  induction s generalizing p with
  | nil =>
      simpa [total] using Walk.nil (R := Overlap) (rankWindow I r F hF p (by simpa [total] using h 0))
  | cons b s ih =>
      let q := p + step b
      have hq (n : ℕ) : RankWindowBounds I r F (q + total (s.take n)) := by
        simpa [q,total,Int.add_assoc] using h (n+1)
      have heq : q + total s = p + total (b :: s) := by simp [q,total,Int.add_assoc]
      have he := ih q hq
      have hStart : RankWindowBounds I r F p := by simpa [total] using h 0
      have hMiddle : RankWindowBounds I r F q := by simpa [total] using hq 0
      have hEnds : oriented Overlap b (rankWindow I r F hF p hStart)
          (rankWindow I r F hF q hMiddle) := by
        cases b
        · have hd : q + 1 = p := by simp [q,step]
          have hp : RankWindowBounds I r F (q+1) := hd.symm ▸ hStart
          have ht := rankWindow_overlap hF q hMiddle hp
          simpa only [hd,oriented, Bool.false_eq_true, ↓reduceIte] using ht
        · simpa [oriented, q,step] using rankWindow_overlap hF p hStart (show RankWindowBounds I r F (p+1) from hMiddle)
      have hwalk := Walk.cons hEnds he
      simpa only [heq] using hwalk

theorem headRankBounds (I : Finset ℕ) (r : ℕ) (hI : r ≤ I.card) :
    RankWindowBounds I r id 0 := by
  intro i
  simpa using i.isLt.trans_le hI

/-- At each shell the chosen head word is based at rank zero. This closed
walk persists at all later stages without requiring new ranks. -/
theorem headWord_base_loop (I : Finset ℕ) (n : ℕ)
    (hI : slidePeak (n+1) + (n+1) + 2 ≤ I.card) :
    Walk Overlap (slideSigns 0 (n+1))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega)))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega))) := by
  let s := slideSigns 0 n
  let p := n+2
  let r := n+1
  let t : ℤ := n+3
  have hs : total s = 1 := total_slideSigns 0 n
  have hPrefix := prefix_slideSigns (p := 0) (l := n) (Nat.zero_le _)
  have hleft (m : ℕ) : RankWindowBounds I r id (0 + total ((copies s (p+1)).take m)) := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    intro i
    simp only [zero_add,id_eq]
    have hi := i.isLt
    rw [slidePeak_succ] at hI
    dsimp [p,r] at *
    push_cast at hhi
    omega
  let G := shiftedLetters r
  have hG : StrictMono G := strictMono_shiftedLetters r
  have hright (m : ℕ) : RankWindowBounds I r G (t + total ((copies (inverse s) p).take m)) := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    intro i
    have hi := i.isLt
    rw [slidePeak_succ] at hI
    dsimp [G,t,p,r] at *
    unfold shiftedLetters
    split <;> push_cast at * <;> omega
  have hLeftTot : 0 + total (copies s (p+1)) = t := by
    simp [t,p,total_copies,hs]
    omega
  have hRightTot : t + total (copies (inverse s) p) = 1 := by
    simp [total_copies,total_inverse,hs,t,p]
    omega
  have hwL := rankWindowWalk I r id strictMono_id _ 0 hleft
  have hwR := rankWindowWalk I r G hG _ t hright
  have he := rankWindow_ext (hF := strictMono_id) (hG := hG)
    (hI := (show RankWindowBounds I r id (0+total (copies s (p+1))) from by
      simpa using hleft (copies s (p+1)).length))
    (hJ := (show RankWindowBounds I r G t from by simpa [total] using hright 0))
    (fun i => by
      rw [hLeftTot]
      change t + i.val = shiftedLetters r (t + i.val)
      unfold shiftedLetters
      rw [if_neg (by dsimp [r,t]; push_cast; omega)])
  rw [he] at hwL
  have hf := rankWindow_ext (hF := hG) (hG := strictMono_id)
    (hI := (show RankWindowBounds I r G (t + total (copies (inverse s) p)) from by
      simpa using hright (copies (inverse s) p).length))
    (hJ := headRankBounds I r (by dsimp [r]; omega))
    (fun i => by
      rw [hRightTot]
      change shiftedLetters r (1+i.val) = 0+i.val
      unfold shiftedLetters
      have hi := i.isLt
      rw [if_pos (by dsimp [r] at *; omega)]
      omega)
  rw [hf] at hwR
  rw [slideSigns_succ (Nat.zero_le n)]
  exact hwL.append hwR

theorem headWord_closed_walk (I : Finset ℕ) (n N : ℕ) (hn : n < N)
    (hI : slidePeak (n+1) + (n+1) + 2 ≤ I.card) :
    Walk Overlap (slideSigns 0 N)
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega)))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega))) := by
  induction N, (Nat.succ_le_of_lt hn) using Nat.le_induction with
  | base => exact headWord_base_loop I n hI
  | succ N hN ih =>
      rw [slideSigns_succ (Nat.zero_le N)]
      exact (ih (by omega)).extend (N+2)

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesRankWindow

-- BEGIN RETAINED MODULE ComparisonProof.SlidesPaddedWalk
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem walk_of_sequence {V : Type*} (R : V → V → Prop) (s : List Bool)
    (p : ℕ → V) (h : ∀ m (hm : m < s.length), oriented R s[m] (p m) (p (m+1))) :
    Walk R s (p 0) (p s.length) := by
  induction s generalizing p with
  | nil => exact .nil _
  | cons b s ih =>
      have hstep : oriented R b (p 0) (p 1) := h 0 (by simp)
      have htail : Walk R s (p 1) (p (s.length+1)) := by
        apply ih (p := fun n => p (n+1))
        intro m hm
        exact h (m+1) (by simpa using hm)
      exact .cons hstep htail

theorem walk_sequence {V : Type*} {R : V → V → Prop} {s : List Bool} {x y : V}
    (h : Walk R s x y) :
    ∃ p : ℕ → V, p 0 = x ∧ p s.length = y ∧
      (∀ m (hm : m < s.length), oriented R s[m] (p m) (p (m+1))) := by
  induction h with
  | nil x => exact ⟨fun _ => x,rfl,rfl,fun _ h => by simp at h⟩
  | @cons b s x y z e h ih =>
      obtain ⟨p,hp0,hpEnd,hp⟩ := ih
      let q : ℕ → V := fun n => Nat.casesOn n x p
      refine ⟨q,rfl,hpEnd,fun m hm => ?_⟩
      cases m with
      | zero =>
          change oriented R b x (p 0)
          simpa only [hp0] using e
      | succ m =>
          have hm' : m < s.length := by simpa using hm
          exact hp m hm'

theorem prefix_total_succ (s : List Bool) {m : ℕ} (hm : m < s.length) :
    total (s.take (m+1)) = total (s.take m) + step s[m] := by
  induction s generalizing m with
  | nil => simp at hm
  | cons a s ih =>
      cases m with
      | zero => simp [total]
      | succ m =>
          have hms : m < s.length := by simpa using hm
          change step a + total (s.take (m+1)) =
            (step a + total (s.take m)) + step s[m]
          rw [ih hms, Int.add_assoc]

abbrev PaddedSlideWord (I : Finset ℕ) (r L : ℕ) :=
  {w : IncreasingWord I r // ∀ i, paddedLetter I L (w.val i)}

def paddedOverlap {I : Finset ℕ} {r L : ℕ} (v w : PaddedSlideWord I r L) : Prop :=
  Overlap v.val w.val

def RankPadding (I : Finset ℕ) (r L : ℕ) (F : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ i : Fin r, (L : ℤ) ≤ F (p + i.val) ∧ F (p + i.val) + (L : ℤ) < I.card

theorem RankPadding.bounds {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ} {p : ℤ}
    (h : RankPadding I r L F p) : RankWindowBounds I r F p := by
  intro i
  obtain ⟨hlo,hhi⟩ := h i
  omega

def paddedRankWindow (I : Finset ℕ) (r L : ℕ) (F : ℤ → ℤ) (hF : StrictMono F)
    (p : ℤ) (h : RankPadding I r L F p) : PaddedSlideWord I r L :=
  ⟨rankWindow I r F hF p h.bounds, fun i => by
    refine ⟨rankLetter_mem I _, ?_, ?_⟩
    · rw [rankWindow_rank]
      have := (h i).1
      omega
    · rw [rankWindow_rank]
      obtain ⟨hlo,hhi⟩ := h i
      omega⟩

theorem paddedRankWindow_ext {I : Finset ℕ} {r L : ℕ} {F G : ℤ → ℤ} {hF : StrictMono F}
    {hG : StrictMono G} {p q : ℤ} {hI : RankPadding I r L F p}
    {hJ : RankPadding I r L G q}
    (h : ∀ a : Fin r, F (p + a.val) = G (q + a.val)) :
    paddedRankWindow I r L F hF p hI = paddedRankWindow I r L G hG q hJ := by
  exact Subtype.ext (rankWindow_ext (hF := hF) (hG := hG)
    (hI := hI.bounds) (hJ := hJ.bounds) h)

theorem paddedRankWindow_overlap {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (p : ℤ) (hI : RankPadding I r L F p) (hJ : RankPadding I r L F (p+1)) :
    paddedOverlap (paddedRankWindow I r L F hF p hI)
      (paddedRankWindow I r L F hF (p+1) hJ) :=
  rankWindow_overlap hF p hI.bounds hJ.bounds

def unitSlideSigns (e : ℤ) : List Bool :=
  List.replicate e.natAbs (decide (0 < e))

def paddedMove {I : Finset ℕ} {r L : ℕ} (e : ℤ) (v w : PaddedSlideWord I r L) : Prop :=
  Walk paddedOverlap (unitSlideSigns e) v w

theorem total_unitSlideSigns (e : ℤ) : total (unitSlideSigns e) = e := by
  rw [show unitSlideSigns e = copies [decide (0<e)] e.natAbs by
      rw [copies_eq_replicate_flatten]
      simp [unitSlideSigns]]
  rw [total_copies]
  by_cases he : 0 < e
  · simp [total,step,he]
    omega
  · simp [total,step,he]
    rw [abs_of_nonpos (le_of_not_gt he)]
    omega

theorem inverse_unitSlideSigns (e : ℤ) : inverse (unitSlideSigns e) = unitSlideSigns (-e) := by
  by_cases he : e = 0
  · simp [he,unitSlideSigns,inverse]
  · by_cases h : 0 < e
    · simp [unitSlideSigns,inverse,h,le_of_lt h]
    · simp [unitSlideSigns,inverse,h,show e < 0 by omega]

theorem prefix_total_unitSlideSigns (e : ℤ) (m : ℕ) :
    min 0 e ≤ total ((unitSlideSigns e).take m) ∧
      total ((unitSlideSigns e).take m) ≤ max 0 e := by
  have htake :
      (unitSlideSigns e).take m = copies [decide (0<e)] (min m e.natAbs) := by
    rw [copies_eq_replicate_flatten]
    simp [unitSlideSigns,List.take_replicate]
  rw [htake,total_copies]
  by_cases he : 0 < e
  · simp only [he, decide_true, total, List.map_singleton, List.sum_singleton,step,
      if_true,mul_one]
    omega
  · simp only [he, decide_false, total, List.map_singleton, List.sum_singleton,step,
      Bool.false_eq_true, if_false, Int.mul_neg, mul_one]
    omega

theorem paddedRankWindow_unitMove {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (a e : ℤ) (hlo hhi : ℤ)
    (ha : hlo ≤ a ∧ a ≤ hhi) (hb : hlo ≤ a+e ∧ a+e ≤ hhi)
    (hPad : ∀ u, hlo ≤ u → u ≤ hhi → RankPadding I r L F u) :
    paddedMove e (paddedRankWindow I r L F hF a (hPad a ha.1 ha.2))
      (paddedRankWindow I r L F hF (a+e) (hPad (a+e) hb.1 hb.2)) := by
  let s := unitSlideSigns e
  let position m := a + total (s.take m)
  have hbound (m : ℕ) : hlo ≤ position m ∧ position m ≤ hhi := by
    obtain ⟨h₁,h₂⟩ := prefix_total_unitSlideSigns e m
    dsimp [position,s]
    omega
  let w m := paddedRankWindow I r L F hF (position m) (hPad _ (hbound m).1 (hbound m).2)
  have hw0 : w 0 = paddedRankWindow I r L F hF a (hPad a ha.1 ha.2) :=
    paddedRankWindow_ext (fun _ => by simp [position,total])
  have hwEnd : w s.length =
      paddedRankWindow I r L F hF (a+e) (hPad (a+e) hb.1 hb.2) :=
    paddedRankWindow_ext (fun _ => by simp [position,s,total_unitSlideSigns])
  unfold paddedMove
  change Walk paddedOverlap s .. 
  rw [← hw0, ← hwEnd]
  apply walk_of_sequence
  intro m hm
  have heq : position (m+1) = position m + step s[m] := by
    dsimp [position]
    rw [prefix_total_succ s hm,Int.add_assoc]
  cases hb' : s[m]
  · have hx : position (m+1)+1 = position m := by simp [heq,hb',step]
    have hp : RankPadding I r L F (position (m+1)+1) :=
      hPad _ (by simpa only [hx] using (hbound m).1) (by simpa only [hx] using (hbound m).2)
    have hh := paddedRankWindow_overlap hF (position (m+1)) (hPad _ (hbound (m+1)).1 (hbound (m+1)).2) hp
    have hh' : paddedRankWindow I r L F hF (position (m+1)+1) hp = w m :=
      paddedRankWindow_ext fun _ => by rw [hx]
    rw [hh'] at hh
    simpa [oriented,hb',w] using hh
  · have hx : position (m+1) = position m + 1 := by simp [heq,hb',step]
    have hp : RankPadding I r L F (position m+1) :=
      hPad _ (by simpa only [← hx] using (hbound (m+1)).1) (by simpa only [← hx] using (hbound (m+1)).2)
    have hh := paddedRankWindow_overlap hF (position m) (hPad _ (hbound m).1 (hbound m).2) hp
    have hh' : paddedRankWindow I r L F hF (position m+1) hp = w (m+1) :=
      paddedRankWindow_ext fun _ => by rw [hx]
    rw [hh'] at hh
    simpa [oriented,hb',w] using hh

theorem paddedRankWindow_macroWalk {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (p e : ℤ) (s : List Bool) (lo hi : ℤ)
    (hPosition : ∀ m, lo ≤ p + e * total (s.take m) ∧ p + e * total (s.take m) ≤ hi)
    (hPad : ∀ u, lo ≤ u → u ≤ hi → RankPadding I r L F u) :
    Walk (paddedMove e) s
      (paddedRankWindow I r L F hF p
        (hPad p (by simpa [total] using (hPosition 0).1) (by simpa [total] using (hPosition 0).2)))
      (paddedRankWindow I r L F hF (p+e*total s)
        (hPad _ (by simpa using (hPosition s.length).1) (by simpa using (hPosition s.length).2))) := by
  let atPos m := p + e * total (s.take m)
  let w m := paddedRankWindow I r L F hF (atPos m)
      (hPad _ (hPosition m).1 (hPosition m).2)
  have hp0 : lo ≤ p ∧ p ≤ hi := by simpa [total] using hPosition 0
  have hpEnd : lo ≤ p+e*total s ∧ p+e*total s ≤ hi := by simpa using hPosition s.length
  have hw0 : w 0 = paddedRankWindow I r L F hF p (hPad p hp0.1 hp0.2) :=
    paddedRankWindow_ext fun _ => by simp [atPos,total]
  have hwEnd : w s.length = paddedRankWindow I r L F hF (p+e*total s)
      (hPad _ hpEnd.1 hpEnd.2) := paddedRankWindow_ext fun _ => by simp [atPos]
  rw [← hw0,← hwEnd]
  apply walk_of_sequence
  intro m hm
  have heq : atPos (m+1) = atPos m + e * step s[m] := by
    dsimp [atPos]
    rw [prefix_total_succ s hm,mul_add,Int.add_assoc]
  cases hs : s[m]
  · have hEq : atPos m = atPos (m+1)+e := by rw [heq,hs]; simp [step]
    have hd : lo ≤ atPos (m+1)+e ∧ atPos (m+1)+e ≤ hi := by
      simpa only [← hEq] using hPosition m
    have hh := paddedRankWindow_unitMove hF (atPos (m+1)) e lo hi (hPosition (m+1)) hd hPad
    have hh' : paddedRankWindow I r L F hF (atPos (m+1)+e) (hPad _ hd.1 hd.2) = w m :=
      paddedRankWindow_ext (fun _ => by rw [← hEq])
    rw [hh'] at hh
    simpa [oriented,hs,w] using hh
  · have hEq : atPos (m+1) = atPos m + e := by rw [heq,hs]; simp [step]
    have hd : lo ≤ atPos m+e ∧ atPos m+e ≤ hi := by
      simpa only [← hEq] using hPosition (m+1)
    have hh := paddedRankWindow_unitMove hF (atPos m) e lo hi (hPosition m) hd hPad
    have hh' : paddedRankWindow I r L F hF (atPos m+e) (hPad _ hd.1 hd.2) = w (m+1) :=
      paddedRankWindow_ext (fun _ => by rw [← hEq])
    rw [hh'] at hh
    simpa [oriented,hs,w] using hh

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesPaddedWalk

-- BEGIN RETAINED MODULE ComparisonProof.SlidesPairs
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons















end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesPairs

-- BEGIN RETAINED MODULE ComparisonProof.SlidesCorridorLabels
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def corridorBaseLabel (b : ℕ) (t : ℤ) : ℤ := (b : ℤ) + 4*t

/-- The original side uses equally spaced ranks. The other side has a changed
middle letter or a slid window, with an increasing extension beyond it. -/
def initialCorridorLabel (b n : ℕ) (useSlide marked : Bool) (t : ℤ) : ℤ :=
  if marked then
    if useSlide then
      if 0 ≤ t ∧ t < (n : ℤ)+1 then corridorBaseLabel b (t+1)
      else if t = (n : ℤ)+1 then corridorBaseLabel b t + 1
      else corridorBaseLabel b t
    else corridorBaseLabel b t + if t = ((n/2 : ℕ) : ℤ) then 1 else 0
  else corridorBaseLabel b t

theorem initialCorridorLabel_bounds (b n : ℕ) (useSlide marked : Bool) (t : ℤ) :
    (b : ℤ)+4*t ≤ initialCorridorLabel b n useSlide marked t ∧
      initialCorridorLabel b n useSlide marked t ≤ (b : ℤ)+4*t+4 := by
  unfold initialCorridorLabel corridorBaseLabel
  split_ifs <;> omega

theorem initialCorridorLabel_strictMono (b n : ℕ) (useSlide marked : Bool) :
    StrictMono (initialCorridorLabel b n useSlide marked) := by
  intro t u h
  unfold initialCorridorLabel corridorBaseLabel
  split_ifs <;> omega

/-- After the turnaround both paths use the same labelling. -/
def returnCorridorLabel (b n : ℕ) (e t : ℤ) : ℤ :=
  if 0 < e then
    if t < ((n:ℤ)+3)*e then corridorBaseLabel b (t-e) else corridorBaseLabel b t
  else
    if t < e then corridorBaseLabel b t else corridorBaseLabel b (t-e)

theorem returnCorridorLabel_strictMono (b n : ℕ) (e : ℤ) :
    StrictMono (returnCorridorLabel b n e) := by
  intro t u h
  unfold returnCorridorLabel corridorBaseLabel
  split_ifs <;> omega

theorem returnedLabel_eq_initial (b n : ℕ) (e : ℤ) (q : Fin (n+1)) :
    returnCorridorLabel b n e (e+q.val) = corridorBaseLabel b q.val := by
  unfold returnCorridorLabel
  by_cases he : 0 < e
  · have hmul : (n : ℤ)+2 ≤ ((n : ℤ)+2)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+2 by omega)
    have hsplit : ((n:ℤ)+3)*e = ((n:ℤ)+2)*e+e := by ring
    have hq := q.isLt
    rw [if_pos he,if_pos (by rw [hsplit]; omega)]
    congr 1
    omega
  · rw [if_neg he,if_neg (by have hq := q.isLt; omega)]
    congr 1
    omega

theorem turnaroundLabels_agree (b n : ℕ) (useSlide marked : Bool)
    {e : ℤ} (he : e ≠ 0) (q : Fin (n+1)) :
    initialCorridorLabel b n useSlide marked (((n:ℤ)+3)*e + q.val) =
      returnCorridorLabel b n e (((n:ℤ)+3)*e + q.val) := by
  let t := ((n:ℤ)+3)*e + (q.val:ℤ)
  have hq := q.isLt
  by_cases hepos : 0 < e
  · have hmul : (n : ℤ)+3 ≤ ((n : ℤ)+3)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+3 by omega)
    have ht : (n:ℤ)+1 < t := by dsimp [t]; omega
    have htm : ¬ t < ((n:ℤ)+3)*e := by dsimp [t]; omega
    change initialCorridorLabel b n useSlide marked t = returnCorridorLabel b n e t
    unfold initialCorridorLabel returnCorridorLabel
    have hmid : ¬ t = (n:ℤ)/2 := by omega
    simp [hepos,htm,show ¬ (0 ≤ t ∧ t < (n:ℤ)+1) by omega,
      show ¬ t = (n:ℤ)+1 by omega,hmid] <;> omega
  · have hmul : ((n:ℤ)+2)*e ≤ -((n:ℤ)+2) := by
      simpa using mul_le_mul_of_nonneg_left (show e ≤ (-1:ℤ) by omega)
        (show (0:ℤ) ≤ (n:ℤ)+2 by omega)
    have hsplit : ((n:ℤ)+3)*e = ((n:ℤ)+2)*e+e := by ring
    have ht : t < e := by dsimp [t]; rw [hsplit]; omega
    have htneg : t < 0 := by omega
    change initialCorridorLabel b n useSlide marked t = returnCorridorLabel b n e t
    simp [initialCorridorLabel,returnCorridorLabel,hepos,ht,
      show ¬ 0 ≤ t by omega, show ¬ t = (n:ℤ)+1 by omega,
      show ¬ t = (n:ℤ)/2 by omega]

def corridorRadius (n : ℕ) (K : ℕ → ℕ) : ℕ :=
  (slidePeak (n+1)+1)*K n

theorem corridorPadding_slack {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) :
    4*(corridorRadius n K + (n+1) + K n)+4+slideLength N+1 ≤ b n := by
  have hL := slideLength_monotone hn
  have hb := hBounds.2.2.2 n
  rw [Nat.mul_assoc] at hb
  have hA : corridorRadius n K + (n+1) + K n ≤
      (slidePeak (n+1)+(n+1)+2)*(K n+1) := by
    unfold corridorRadius
    have hh : 0 ≤ (n+1)*K n := Nat.zero_le _
    nlinarith
  omega

theorem nearCenter_is_padding {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1)
    {z : ℤ} (hlo : (b n:ℤ)-4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)-4 ≤ z)
    (hhi : z ≤ (b n:ℤ)+4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)+4) :
    (slideLength N:ℤ) ≤ z ∧ z+(slideLength N:ℤ) < I.card := by
  have hSlack := corridorPadding_slack hBounds hn
  have hSlack' : 4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)+4+(slideLength N:ℤ)+1 ≤ b n := by
    exact_mod_cast hSlack
  rw [hI]
  push_cast
  omega

theorem padding_initialCorridor {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1) (useSlide marked : Bool) (p : ℤ)
    (hp : -(corridorRadius n K : ℤ) ≤ p ∧ p ≤ corridorRadius n K) :
    RankPadding I (n+1) (slideLength N) (initialCorridorLabel (b n) n useSlide marked) p := by
  intro q
  obtain ⟨hlo,hhi⟩ := initialCorridorLabel_bounds (b n) n useSlide marked (p+(q.val:ℤ))
  have hq := q.isLt
  exact nearCenter_is_padding hBounds hn hI (by omega) (by omega)

theorem padding_returnCorridor {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1) (e p : ℤ)
    (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (hp : -(corridorRadius n K : ℤ) ≤ p ∧ p ≤ corridorRadius n K) :
    RankPadding I (n+1) (slideLength N) (returnCorridorLabel (b n) n e) p := by
  intro q
  apply nearCenter_is_padding hBounds hn hI <;>
  unfold returnCorridorLabel corridorBaseLabel <;>
  have hq := q.isLt <;>
  split_ifs <;> omega



end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesCorridorLabels

-- BEGIN RETAINED MODULE ComparisonProof.SlidesCorridorShell
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem controlled_mul_position {K M : ℕ} {e z : ℤ}
    (he : -(K : ℤ) ≤ e ∧ e ≤ K) (hz : 0 ≤ z ∧ z ≤ M) :
    -((M : ℤ)*K) ≤ e*z ∧ e*z ≤ (M:ℤ)*K := by
  have hK : (0:ℤ) ≤ K := by positivity
  constructor
  · calc
      -((M:ℤ)*K) = (-(K:ℤ))*(M:ℤ) := by ring
      _ ≤ (-(K:ℤ))*z := mul_le_mul_of_nonpos_left hz.2 (by omega)
      _ ≤ e*z := mul_le_mul_of_nonneg_right he.1 hz.1
  · calc
      e*z ≤ (K:ℤ)*z := mul_le_mul_of_nonneg_right he.2 hz.1
      _ ≤ (K:ℤ)*M := mul_le_mul_of_nonneg_left hz.2 hK
      _ = (M:ℤ)*K := Int.mul_comm ..

theorem radius_controls_mul_position {n K0 : ℕ} (K : ℕ → ℕ) {e z : ℤ}
    (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (hz : 0 ≤ z ∧ z ≤ K0) (hPeak : K0 ≤ slidePeak (n+1)) :
    -(corridorRadius n K : ℤ) ≤ e*z ∧ e*z ≤ corridorRadius n K := by
  obtain ⟨hlo,hhi⟩ := controlled_mul_position he hz
  have hle : (K0:ℤ)*K n ≤ corridorRadius n K := by
    exact_mod_cast (Nat.mul_le_mul_right (K n) (hPeak.trans (Nat.le_succ _)))
  omega

def corridorStartWord {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1) (useSlide marked : Bool) :
    PaddedSlideWord I (n+1) (slideLength N) :=
  paddedRankWindow I (n+1) (slideLength N)
    (initialCorridorLabel (b n) n useSlide marked)
    (initialCorridorLabel_strictMono (b n) n useSlide marked) 0
    (padding_initialCorridor hBounds hn hI useSlide marked 0 (by constructor <;> omega))

theorem corridorStartWord_rank {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1) (useSlide marked : Bool)
    (q : Fin (n+1)) :
    alphabetRank I (corridorStartWord hBounds hn I hI useSlide marked |>.val.val q) =
      (initialCorridorLabel (b n) n useSlide marked (q.val:ℤ)).toNat := by
  unfold corridorStartWord paddedRankWindow
  simpa only [rankWindow_rank,zero_add]

theorem corridorWord_processed {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (useSlide marked : Bool) (e : ℤ) (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (he0 : marked = true → e ≠ 0) :
    Walk (paddedMove e) (slideSigns N (n+1))
      (corridorStartWord hBounds hn I hI useSlide marked)
      (corridorStartWord hBounds hn I hI useSlide false) := by
  by_cases hz : e=0
  · have hnmark : marked = false := by
      cases marked
      · rfl
      · exact (he0 rfl hz).elim
    subst marked
    subst e
    apply walk_of_sequence (p := fun _ => corridorStartWord hBounds hn I hI useSlide false)
    intro m hm
    cases hs : (slideSigns N (n+1))[m] <;>
      simpa [oriented,hs,paddedMove,unitSlideSigns] using
        (Walk.nil (R := paddedOverlap) (corridorStartWord hBounds hn I hI useSlide false))
  let s := slideSigns N n
  let p := n+2
  let a : ℤ := ((n:ℤ)+3)*e
  let F := initialCorridorLabel (b n) n useSlide marked
  let G := returnCorridorLabel (b n) n e
  let r := n+1
  let L := slideLength N
  let rad : ℤ := corridorRadius n K
  have hs : total s = 1 := total_slideSigns N n
  have hPrefix := prefix_slideSigns hn
  have hLeft (m : ℕ) :
      -rad ≤ 0+e*total ((copies s (p+1)).take m) ∧
        0+e*total ((copies s (p+1)).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    have hB : total ((copies s (p+1)).take m) ≤ (slidePeak (n+1):ℤ) := by
      change total ((copies s p.succ).take m) ≤ (slidePeak (n+1):ℤ)
      rw [slidePeak_succ]
      push_cast
      push_cast at hhi
      dsimp [p] at *
      omega
    simpa [rad] using radius_controls_mul_position K he ⟨hlo,hB⟩ (le_refl _)
  have hRight (m : ℕ) :
      -rad ≤ a+e*total ((copies (inverse s) p).take m) ∧
        a+e*total ((copies (inverse s) p).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    let z := (n:ℤ)+3 + total ((copies (inverse s) p).take m)
    have hOK : 0 ≤ z ∧ z ≤ (slidePeak (n+1):ℤ) := by
      dsimp [p,z] at *
      rw [slidePeak_succ]
      push_cast at *
      omega
    have hmul := radius_controls_mul_position K he hOK (le_refl _)
    have hReassoc : a+e*total ((copies (inverse s) p).take m) = e*z := by
      simp [a,z]
      ring
    rw [hReassoc]
    exact hmul
  have hpF : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L F x :=
    fun x ha hb => padding_initialCorridor hBounds hn hI useSlide marked x ⟨ha,hb⟩
  have hpG : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L G x :=
    fun x ha hb => padding_returnCorridor hBounds hn hI e x he ⟨ha,hb⟩
  have hTotalL : 0+e*total (copies s (p+1)) = a := by
    simp [total_copies,hs,a,p]
    push_cast
    ring
  have hTotalR : a+e*total (copies (inverse s) p) = e := by
    simp [total_copies,total_inverse,hs,a,p]
    push_cast
    ring
  have hwL := paddedRankWindow_macroWalk (initialCorridorLabel_strictMono (b n) n useSlide marked)
    0 e (copies s (p+1)) (-rad) rad hLeft hpF
  have hwR := paddedRankWindow_macroWalk (returnCorridorLabel_strictMono (b n) n e)
    a e (copies (inverse s) p) (-rad) rad hRight hpG
  have hLeftEnd : RankPadding I r L F (0+e*total (copies s (p+1))) := hpF _
    (by simpa using (hLeft (copies s (p+1)).length).1)
    (by simpa using (hLeft (copies s (p+1)).length).2)
  have hRightStart : RankPadding I r L G a := hpG _
    (by simpa [total] using (hRight 0).1) (by simpa [total] using (hRight 0).2)
  have hRightEnd : RankPadding I r L G (a+e*total (copies (inverse s) p)) := hpG _
    (by simpa using (hRight (copies (inverse s) p).length).1)
    (by simpa using (hRight (copies (inverse s) p).length).2)
  have hGlue :=
    paddedRankWindow_ext (hF := initialCorridorLabel_strictMono (b n) n useSlide marked)
      (hG := returnCorridorLabel_strictMono (b n) n e) (hI := hLeftEnd)
      (hJ := hRightStart) (fun q => by
        rw [hTotalL]
        exact turnaroundLabels_agree (b n) n useSlide marked hz q)
  have hEnd :=
    paddedRankWindow_ext (hF := returnCorridorLabel_strictMono (b n) n e)
      (hG := initialCorridorLabel_strictMono (b n) n useSlide false) (hI := hRightEnd)
      (hJ := padding_initialCorridor hBounds hn hI useSlide false 0 (by constructor <;> omega))
      (fun q => by
        rw [hTotalR]
        simpa [initialCorridorLabel] using returnedLabel_eq_initial (b n) n e q)
  rw [hGlue] at hwL
  rw [hEnd] at hwR
  rw [slideSigns_succ hn]
  exact hwL.append hwR

theorem walk_replay_of_common_endpoint {V : Type*} {R : V → V → Prop}
    {s : List Bool} {x y : V} (hx : Walk R s x x) (hy : Walk R s y x) (r : ℕ) :
    Walk R (extendSigns s r) y x := (hy.append (hx.repeat r)).append (hx.reverse.repeat r)

theorem corridorWord_walk {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (useSlide marked : Bool) (e : ℤ) (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (he0 : marked = true → e ≠ 0) (l : ℕ) (hl : N ≤ l) :
    ∃ z : PaddedSlideWord I (n+1) (slideLength N),
      Walk (paddedMove e) (slideSigns N l) (corridorStartWord hBounds hn I hI useSlide marked) z ∧
      (n < l → z = corridorStartWord hBounds hn I hI useSlide false) := by
  by_cases hnl : n < l
  · refine ⟨corridorStartWord hBounds hn I hI useSlide false,?_,fun _ => rfl⟩
    have hproc (side : Bool) (hside : side = true → e ≠ 0) :=
      corridorWord_processed hBounds hn I hI useSlide side e he hside
    have hx : Walk (paddedMove e) (slideSigns N (n+1))
        (corridorStartWord hBounds hn I hI useSlide false)
        (corridorStartWord hBounds hn I hI useSlide false) :=
      hproc false (by simp)
    have hy := hproc marked he0
    have hb : n + 1 ≤ l := by omega
    clear hl hnl
    induction l, hb using Nat.le_induction with
    | base => exact hy
    | succ l hl ih =>
        have hloop (r : ℕ) (hr : n+1 ≤ r) :
            Walk (paddedMove e) (slideSigns N r) (corridorStartWord hBounds hn I hI useSlide false)
              (corridorStartWord hBounds hn I hI useSlide false) := by
          induction r, hr using Nat.le_induction with
          | base => exact hx
          | succ r hr hr' =>
              rw [slideSigns_succ (by omega : N ≤ r)]
              exact hr'.extend (r+2)
        rw [slideSigns_succ (by omega : N ≤ l)]
        exact walk_replay_of_common_endpoint (hloop l hl) ih (l+2)
  · let F := initialCorridorLabel (b n) n useSlide marked
    let rad : ℤ := corridorRadius n K
    let r := n+1
    have hB (m : ℕ) : -rad ≤ 0+e*total ((slideSigns N l).take m) ∧
        0+e*total ((slideSigns N l).take m) ≤ rad := by
      simpa [rad] using radius_controls_mul_position K he (prefix_slideSigns hl m)
        (slidePeak_monotone (show l ≤ n+1 by omega))
    have hp : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r (slideLength N) F x :=
      fun x ha hb => padding_initialCorridor hBounds hn hI useSlide marked x ⟨ha,hb⟩
    have hw := paddedRankWindow_macroWalk (initialCorridorLabel_strictMono (b n) n useSlide marked)
      0 e (slideSigns N l) (-rad) rad hB hp
    exact ⟨_,hw,fun h => (hnl h).elim⟩

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesCorridorShell

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedPaths
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev TaggedPaddedWord (I : Finset ℕ) (r L : ℕ) :=
  PaddedSlideWord I r L × (Fin r → Cantor)

def tagPaddedWord {I : Finset ℕ} {r L : ℕ} (tags : ℕ → Cantor)
    (w : PaddedSlideWord I r L) : TaggedPaddedWord I r L :=
  (w,tags ∘ w.val.val)

def taggedPaddedOverlap {I : Finset ℕ} {r L : ℕ}
    (x y : TaggedPaddedWord I r L) : Prop :=
  paddedOverlap x.1 y.1 ∧ ∀ i j : Fin r, i.val + 1 = j.val → x.2 j = y.2 i

def taggedPaddedMove {I : Finset ℕ} {r L : ℕ} (e : ℤ)
    (x y : TaggedPaddedWord I r L) : Prop :=
  Walk taggedPaddedOverlap (unitSlideSigns e) x y

theorem tagPaddedWord_congr {I : Finset ℕ} {r L : ℕ} {τ δ : ℕ → Cantor}
    (w : PaddedSlideWord I r L) (h : ∀ q, τ (w.val.val q) = δ (w.val.val q)) :
    tagPaddedWord τ w = tagPaddedWord δ w :=
  Prod.ext rfl (funext h)

theorem tagPaddedWord_overlap {I : Finset ℕ} {r L : ℕ}
    {x y : PaddedSlideWord I r L} (τ : ℕ → Cantor) (h : paddedOverlap x y) :
    taggedPaddedOverlap (tagPaddedWord τ x) (tagPaddedWord τ y) :=
  ⟨h,fun i j hij => congrArg τ (h.1 i j hij)⟩

theorem tagPaddedWord_walk {I : Finset ℕ} {r L : ℕ} {x y : PaddedSlideWord I r L}
    {s : List Bool} (τ : ℕ → Cantor) (h : Walk paddedOverlap s x y) :
    Walk taggedPaddedOverlap s (tagPaddedWord τ x) (tagPaddedWord τ y) :=
  h.map _ (fun _ _ => tagPaddedWord_overlap τ)

theorem tagPaddedWord_macroWalk {I : Finset ℕ} {r L : ℕ} {x y : PaddedSlideWord I r L}
    {e : ℤ} {s : List Bool} (τ : ℕ → Cantor) (h : Walk (paddedMove e) s x y) :
    Walk (taggedPaddedMove e) s (tagPaddedWord τ x) (tagPaddedWord τ y) :=
  h.map _ (fun _ _ => tagPaddedWord_walk τ)

theorem turnaround_avoids_middleRank (n : ℕ) {e : ℤ} (he : e ≠ 0) (q : Fin (n+1)) :
    ((n:ℤ)+3)*e + q.val ≠ ((n/2 : ℕ):ℤ) := by
  have hq := q.isLt
  by_cases hp : 0 < e
  · have hh : (n : ℤ)+3 ≤ ((n:ℤ)+3)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+3 by omega)
    omega
  · have hh : ((n:ℤ)+3)*e ≤ -((n:ℤ)+3) := by
      simpa using mul_le_mul_of_nonneg_left (show e ≤ (-1:ℤ) by omega)
        (show (0:ℤ) ≤ (n:ℤ)+3 by omega)
    omega

theorem taggedCorridor_processed {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (τ δ : ℕ → Cantor) (e : ℤ) (he : -(K n:ℤ) ≤ e ∧ e ≤ K n)
    (hExcept : ∀ m ∈ I, alphabetRank I m ≠ b n + 4*(n/2) → τ m = δ m)
    (hZero : e = 0 → ∀ m ∈ I, τ m = δ m) :
    Walk (taggedPaddedMove e) (slideSigns N (n+1))
      (tagPaddedWord τ (corridorStartWord hBounds hn I hI false false))
      (tagPaddedWord δ (corridorStartWord hBounds hn I hI false false)) := by
  by_cases hz : e=0
  · have hSame := tagPaddedWord_congr (corridorStartWord hBounds hn I hI false false)
      (fun q => hZero hz _ ((corridorStartWord hBounds hn I hI false false).val.property.2 q))
    rw [hSame]
    exact tagPaddedWord_macroWalk δ (corridorWord_processed hBounds hn I hI false false e he (by simp))
  let s := slideSigns N n
  let p := n+2
  let a : ℤ := ((n:ℤ)+3)*e
  let F := initialCorridorLabel (b n) n false false
  let G := returnCorridorLabel (b n) n e
  let r := n+1
  let L := slideLength N
  let rad : ℤ := corridorRadius n K
  have hs : total s = 1 := total_slideSigns N n
  have hPrefix := prefix_slideSigns hn
  have hLeft (m : ℕ) : -rad ≤ 0+e*total ((copies s (p+1)).take m) ∧
      0+e*total ((copies s (p+1)).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    have hB : total ((copies s (p+1)).take m) ≤ (slidePeak (n+1):ℤ) := by
      change total ((copies s p.succ).take m) ≤ (slidePeak (n+1):ℤ)
      rw [slidePeak_succ]
      push_cast
      dsimp [p] at *
      omega
    simpa [rad] using radius_controls_mul_position K he ⟨hlo,hB⟩ (le_refl _)
  have hRight (m : ℕ) : -rad ≤ a+e*total ((copies (inverse s) p).take m) ∧
      a+e*total ((copies (inverse s) p).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    let z := (n:ℤ)+3 + total ((copies (inverse s) p).take m)
    have hOK : 0 ≤ z ∧ z ≤ (slidePeak (n+1):ℤ) := by
      dsimp [p,z] at *
      rw [slidePeak_succ]
      push_cast at *
      omega
    have hmul := radius_controls_mul_position K he hOK (le_refl _)
    have hReassoc : a+e*total ((copies (inverse s) p).take m) = e*z := by
      simp [a,z]
      ring
    rw [hReassoc]
    exact hmul
  have hpF : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L F x :=
    fun x ha hb => padding_initialCorridor hBounds hn hI false false x ⟨ha,hb⟩
  have hpG : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L G x :=
    fun x ha hb => padding_returnCorridor hBounds hn hI e x he ⟨ha,hb⟩
  have hTotalL : 0+e*total (copies s (p+1)) = a := by
    simp [total_copies,hs,a,p]
    push_cast
    ring
  have hTotalR : a+e*total (copies (inverse s) p) = e := by
    simp [total_copies,total_inverse,hs,a,p]
    push_cast
    ring
  let hF := initialCorridorLabel_strictMono (b n) n false false
  let hG := returnCorridorLabel_strictMono (b n) n e
  have hLeftEnd : RankPadding I r L F (0+e*total (copies s (p+1))) := hpF _
    (by simpa using (hLeft (copies s (p+1)).length).1)
    (by simpa using (hLeft (copies s (p+1)).length).2)
  have hRightStart : RankPadding I r L G a := hpG _
    (by simpa [total] using (hRight 0).1) (by simpa [total] using (hRight 0).2)
  have hRightEnd : RankPadding I r L G (a+e*total (copies (inverse s) p)) := hpG _
    (by simpa using (hRight (copies (inverse s) p).length).1)
    (by simpa using (hRight (copies (inverse s) p).length).2)
  let turnL := paddedRankWindow I r L F hF _ hLeftEnd
  let turnR := paddedRankWindow I r L G hG _ hRightStart
  have hGlue : turnL = turnR := paddedRankWindow_ext (fun q => by
    rw [hTotalL]
    exact turnaroundLabels_agree (b n) n false false hz q)
  have hTags : tagPaddedWord τ turnL = tagPaddedWord δ turnR := by
    rw [← hGlue]
    apply tagPaddedWord_congr
    intro q
    apply hExcept _ (turnL.val.property.2 q)
    have hNonneg := (hLeftEnd q).1
    change _ ≤ F (0+e*total (copies s (p+1)) + q.val) at hNonneg
    change alphabetRank I (rankWindow I r F hF _ hLeftEnd.bounds |>.val q) ≠ _
    rw [rankWindow_rank,hTotalL]
    rw [hTotalL] at hNonneg
    have hd := turnaround_avoids_middleRank n hz q
    change ((b n : ℤ)+4*(a + (q.val:ℤ))).toNat ≠ b n + 4*(n/2)
    change (L : ℤ) ≤ (b n : ℤ)+4*(a + (q.val:ℤ)) at hNonneg
    change a + (q.val:ℤ) ≠ ((n/2 : ℕ):ℤ) at hd
    omega
  have hEnd :=
    paddedRankWindow_ext (hF := hG) (hG := hF) (hI := hRightEnd)
      (hJ := padding_initialCorridor hBounds hn hI false false 0 (by constructor <;> omega))
      (fun q => by rw [hTotalR]; simpa [initialCorridorLabel] using returnedLabel_eq_initial (b n) n e q)
  have hwL := tagPaddedWord_macroWalk τ (paddedRankWindow_macroWalk hF
    0 e (copies s (p+1)) (-rad) rad hLeft hpF)
  have hwR := tagPaddedWord_macroWalk δ (paddedRankWindow_macroWalk hG
    a e (copies (inverse s) p) (-rad) rad hRight hpG)
  change Walk _ _ _ (tagPaddedWord τ turnL) at hwL
  rw [hTags] at hwL
  rw [hEnd] at hwR
  rw [slideSigns_succ hn]
  exact hwL.append hwR

theorem taggedCorridor_shell {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (e : ℤ) (he : -(K n:ℤ) ≤ e ∧ e ≤ K n) (l : ℕ) (hl : N ≤ l) :
    ∃ W : PaddedSlideWord I (n+1) (slideLength N),
      ∀ (τ δ : ℕ → Cantor),
        (∀ m ∈ I, alphabetRank I m ≠ b n + 4*(n/2) → τ m = δ m) →
        (e = 0 → ∀ m ∈ I, τ m = δ m) →
        Walk (taggedPaddedMove e) (slideSigns N l)
          (tagPaddedWord τ (corridorStartWord hBounds hn I hI false false))
          (tagPaddedWord (if n<l then δ else τ) W) := by
  classical
  by_cases hnl : n<l
  · refine ⟨corridorStartWord hBounds hn I hI false false,fun τ δ hExc hZero => ?_⟩
    rw [if_pos hnl]
    have hY := taggedCorridor_processed hBounds hn I hI τ δ e he hExc hZero
    have hX := taggedCorridor_processed hBounds hn I hI δ δ e he (by simp) (by simp)
    have hb : n+1 ≤ l := by omega
    clear hl hnl
    induction l, hb using Nat.le_induction with
    | base => exact hY
    | succ l hl ih =>
      have hloop (r : ℕ) (hr : n+1 ≤ r) :
          Walk (taggedPaddedMove e) (slideSigns N r)
            (tagPaddedWord δ (corridorStartWord hBounds hn I hI false false))
            (tagPaddedWord δ (corridorStartWord hBounds hn I hI false false)) := by
        induction r, hr using Nat.le_induction with
        | base => exact hX
        | succ r hr hr' =>
          rw [slideSigns_succ (by omega : N ≤ r)]
          exact hr'.extend (r+2)
      rw [slideSigns_succ (by omega : N ≤ l)]
      exact walk_replay_of_common_endpoint (hloop l hl) ih (l+2)
  · obtain ⟨W,hW,_⟩ := corridorWord_walk hBounds hn I hI false false e he (by simp) l hl
    exact ⟨W,fun τ δ _ _ => by simpa only [if_neg hnl] using tagPaddedWord_macroWalk τ hW⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedPaths

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTailData
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev CorridorTail {k : ℕ} (I : SlideAlphabets k) (N : ℕ) (j : Fin k) :=
  ∀ n : {n : ℕ // N ≤ n}, PaddedSlideWord (I n.val j) (n.val+1) (slideLength N)

abbrev CorridorTailProduct {k : ℕ} (I : SlideAlphabets k) (N : ℕ) :=
  ∀ j : Fin k, CorridorTail I N j

noncomputable def corridorTester {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) : TesterSpace k :=
  slideBoxDecode hI (fun n j =>
    if h : N ≤ n then
      ⟨fun q => (w j ⟨n,h⟩).val.val ⟨q.val,by simpa only [Nat.zero_add] using q.isLt⟩,
        fun _ _ hq => (w j ⟨n,h⟩).val.property.1 hq,
        fun _ => (w j ⟨n,h⟩).val.property.2 _⟩
    else slideBoxEncode hHead n j)

theorem corridorTester_mem {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) : corridorTester hI hHead w ∈ slideBox I :=
  slideBoxDecode_mem hI _

theorem corridorTester_tail_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) (j : Fin k) (n : ℕ) (hn : N ≤ n) :
    shellWord ((corridorTester hI hHead w) j) n = (w j ⟨n,hn⟩).val.val := by
  funext q
  unfold corridorTester
  rw [slideBoxDecode_shell]
  simp [hn]

theorem corridorTester_head_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) :
    agreeBefore N (corridorTester hI hHead w) head := by
  intro n hn j
  funext q
  unfold corridorTester
  rw [slideBoxDecode_shell]
  simp [Nat.not_le_of_lt hn,slideBoxEncode]

theorem corridorTester_paddedSlide {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    {x y : CorridorTailProduct I N} (j : Fin k) (hOther : ∀ i, i ≠ j → x i = y i)
    (hMove : ∀ n : {n : ℕ // N ≤ n}, paddedOverlap (x j n) (y j n)) :
    paddedSlide I N j (corridorTester hI hHead x) (corridorTester hI hHead y) := by
  have hInit : agreeBefore N (corridorTester hI hHead x) (corridorTester hI hHead y) :=
    fun n hn i => (corridorTester_head_word hI hHead x n hn i).trans
      (corridorTester_head_word hI hHead y n hn i).symm
  refine ⟨corridorTester_mem hI hHead x,corridorTester_mem hI hHead y,⟨hInit,?_,?_⟩,?_⟩
  · intro i hi
    apply shellWords_injective
    intro n
    by_cases hn : N ≤ n
    · rw [corridorTester_tail_word hI hHead x i n hn,corridorTester_tail_word hI hHead y i n hn,hOther i hi]
    · exact hInit n (Nat.lt_of_not_le hn) i
  · intro n hn q
    rw [corridorTester_tail_word hI hHead x j n hn,corridorTester_tail_word hI hHead y j n hn]
    exact (hMove ⟨n,hn⟩).1 q.castSucc q.succ rfl
  · intro n hn q
    rw [corridorTester_tail_word hI hHead x j n hn,corridorTester_tail_word hI hHead y j n hn]
    exact ⟨(x j ⟨n,hn⟩).property q,(y j ⟨n,hn⟩).property q⟩







end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesTailData

-- BEGIN RETAINED MODULE ComparisonProof.SlidesRank
section




set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def slideLinearMap {D k : ℕ} (T : SlideMatrix D k) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin D → ℝ) where
  toFun := slideMatReal T
  map_add' := by
    intro a b
    funext i
    simp only [slideMatReal, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    funext i
    change (∑ j : Fin k, (T i j : ℝ) * (r * a j)) = r * ∑ j : Fin k, (T i j : ℝ) * a j
    rw [Finset.mul_sum]
    congr 1
    funext j
    ring



theorem slideMatrix_columns_bound {k D N : ℕ} {a a' : Fin k → Quadrant D}
    (hCrop : ∀ j i, a j i ≤ cropBound N ∧ a' j i ≤ cropBound N) :
    ∀ i j, (slideMatrix a a' i j).natAbs ≤ cropBound N := by
  intro i j
  obtain ⟨ha,hb⟩ := hCrop j i
  change ((a' j i : ℤ) - (a j i : ℤ)).natAbs ≤ cropBound N
  omega







end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesRank

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTransportUnits
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def quadrantOfIntSite {D : ℕ} (v : IntSite D) : Quadrant D := fun i => (v i).toNat

def siteShiftBy {D : ℕ} (v t : IntSite D) (n : ℤ) : IntSite D := fun i => v i+n*t i

theorem symbol_of_cropWitness {D : ℕ} {A : Type*} {x y : Quadrant D → A} {a b : Quadrant D}
    (h : forward a x = forward b y) (v : IntSite D)
    (hv : ∀ i, (a i : ℤ) ≤ v i) :
    x (quadrantOfIntSite v) =
      y (quadrantOfIntSite (fun i => v i+((b i:ℤ)-(a i:ℤ)))) := by
  let w : Quadrant D := fun i => (v i).toNat-a i
  have he : x (w+a) = y (w+b) := congrFun h w
  have ha : w+a = quadrantOfIntSite v := by
    funext i
    change (v i).toNat - a i + a i = (v i).toNat
    have := hv i
    omega
  have hb : w+b = quadrantOfIntSite (fun i => v i+((b i:ℤ)-(a i:ℤ))) := by
    funext i
    change (v i).toNat - a i + b i = (v i+((b i:ℤ)-(a i:ℤ))).toNat
    have := hv i
    omega
  rw [ha,hb] at he
  exact he









end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesTransportUnits

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTransportMacro
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof



def prefixCoefficients {k : ℕ} (c : IntSite k) (m : ℕ) : IntSite k :=
  fun j => if j.val < m then c j else 0



theorem slideMatInt_add {D k : ℕ} (T : SlideMatrix D k) (c e : IntSite k) :
    slideMatInt T (c+e) = slideMatInt T c + slideMatInt T e := by
  funext i
  simp [slideMatInt,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem slideMatInt_single {D k : ℕ} (T : SlideMatrix D k) (j : Fin k) (e : ℤ) (i : Fin D) :
    slideMatInt T (Pi.single j e) i = T i j * e := by
  unfold slideMatInt
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

theorem slideMatInt_neg {D k : ℕ} (T : SlideMatrix D k) (c : IntSite k) :
    slideMatInt T (-c) = -slideMatInt T c := by
  funext i
  simp [slideMatInt,Pi.neg_apply]

theorem coefficientNorm_neg {k : ℕ} (c : IntSite k) :
    coefficientNorm (-c) = coefficientNorm c := by
  simp [coefficientNorm,Pi.neg_apply]

theorem natAbs_sum_bound {ι : Type*} {s : Finset ι} (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left hs _)

theorem slideMatInt_natAbs_bound {D k : ℕ} (T : SlideMatrix D k) (J : ℕ)
    (hT : ∀ i j, (T i j).natAbs ≤ J) (c : IntSite k) (i : Fin D) :
    (slideMatInt T c i).natAbs ≤ J * coefficientNorm c := by
  unfold slideMatInt coefficientNorm
  rw [Finset.mul_sum]
  exact (natAbs_sum_bound _).trans (Finset.sum_le_sum fun j _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (hT i j))

theorem natAbs_total_unitSlideSigns_le (e : ℤ) (m : ℕ) :
    (total ((unitSlideSigns e).take m)).natAbs ≤ e.natAbs := by
  obtain ⟨ha,hb⟩ := prefix_total_unitSlideSigns e m
  by_cases he : 0 ≤ e
  · rw [min_eq_left he] at ha
    rw [max_eq_right he] at hb
    omega
  · rw [min_eq_right (by omega : e ≤ 0)] at ha
    rw [max_eq_left (by omega : e ≤ 0)] at hb
    omega

theorem prefixCoefficients_add_single {k : ℕ} (c : IntSite k) (j : Fin k) :
    prefixCoefficients c (j.val+1) = prefixCoefficients c j.val + Pi.single j (c j) := by
  classical
  funext i
  by_cases hi : i=j
  · subst i
    simp [prefixCoefficients]
  · have hval : i.val ≠ j.val := fun h => hi (Fin.ext h)
    have hiff : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp [prefixCoefficients,hiff,Pi.single_eq_of_ne hi]

theorem coefficientNorm_prefix_add_single {k : ℕ}
    (c : IntSite k) (j : Fin k) (z : ℤ) (hz : z.natAbs ≤ (c j).natAbs) :
    coefficientNorm (prefixCoefficients c j.val + Pi.single j z) ≤ coefficientNorm c := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=j
  · subst i
    simpa [prefixCoefficients] using hz
  · simp only [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero,prefixCoefficients]
    split <;> simp









end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTransportMacro

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedTransport
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev TaggedCorridorTail {k : ℕ} (I : SlideAlphabets k) (N : ℕ) (j : Fin k) :=
  ∀ n : {n : ℕ // N ≤ n}, TaggedPaddedWord (I n.val j) (n.val+1) (slideLength N)

abbrev TaggedCorridorTailProduct {k : ℕ} (I : SlideAlphabets k) (N : ℕ) :=
  ∀ j : Fin k, TaggedCorridorTail I N j

def taggedTailAdjacent {k N : ℕ} {I : SlideAlphabets k} (j : Fin k)
    (X Y : TaggedCorridorTailProduct I N) : Prop :=
  (∀ i : Fin k, i ≠ j → X i = Y i) ∧
    ∀ n : {n : ℕ // N ≤ n}, taggedPaddedOverlap (X j n) (Y j n)

def taggedCorridorMacro {k N : ℕ} {I : SlideAlphabets k} (c : IntSite k)
    (X Y : TaggedCorridorTailProduct I N) : Prop :=
  ∀ j n, taggedPaddedMove (c j) (X j n) (Y j n)

def mixTaggedCorridorTail {k N : ℕ} {I : SlideAlphabets k}
    (X Y : TaggedCorridorTailProduct I N) (m : ℕ) : TaggedCorridorTailProduct I N :=
  fun j => if j.val < m then Y j else X j

def TaggedCropWitnesses {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    (f : TaggedCorridorTailProduct I N → Quadrant D → A) (a b : Fin k → Quadrant D) : Prop :=
  (∀ j i, a j i ≤ cropBound N ∧ b j i ≤ cropBound N) ∧
    (∀ j X Y, taggedTailAdjacent j X Y → forward (a j) (f X) = forward (b j) (f Y))

theorem tagged_one_component_corridor {k N : ℕ} {I : SlideAlphabets k}
    {j : Fin k} {X Y : TaggedCorridorTailProduct I N} {e : ℤ}
    (hOther : ∀ i, i ≠ j → X i = Y i)
    (hWalk : ∀ n : {n : ℕ // N ≤ n}, taggedPaddedMove e (X j n) (Y j n)) :
    Walk (taggedTailAdjacent j) (unitSlideSigns e) X Y := by
  classical
  let update (w : TaggedCorridorTail I N j) : TaggedCorridorTailProduct I N := Function.update X j w
  have hw : Walk (fun x y : TaggedCorridorTail I N j => ∀ n, taggedPaddedOverlap (x n) (y n))
      (unitSlideSigns e) (X j) (Y j) := Walk.pi hWalk
  have hm := hw.map update (fun U V huv => show taggedTailAdjacent j (update U) (update V) from
    ⟨fun i hi => by simp [update,Function.update_of_ne hi],fun n => by simpa [update] using huv n⟩)
  have hX : update (X j) = X := Function.update_eq_self _ _
  have hY : update (Y j) = Y := by
    funext i
    by_cases hi : i=j
    · subst i
      simp [update]
    · simp [update,Function.update_of_ne hi,hOther i hi]
  rwa [hX,hY] at hm

theorem taggedTail_edge_transport {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {f : TaggedCorridorTailProduct I N → Quadrant D → A} {a b : Fin k → Quadrant D}
    (hCrops : TaggedCropWitnesses f a b)
    (j : Fin k) {X Y : TaggedCorridorTailProduct I N} {sgn : Bool}
    (hAdj : oriented (taggedTailAdjacent j) sgn X Y) (v : IntSite D)
    (hv : ∀ i, (cropBound N:ℤ) ≤ v i) :
    let t : IntSite D := fun i => slideMatrix a b i j
    f X (quadrantOfIntSite v) = f Y (quadrantOfIntSite (siteShiftBy v t (step sgn))) := by
  dsimp only
  cases sgn
  · have hW := hCrops.2 j Y X hAdj
    have hEq := symbol_of_cropWitness hW.symm v (fun i =>
      (show (b j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrops.1 j i).2).trans (hv i))
    convert hEq using 2
    funext i
    simp [quadrantOfIntSite,siteShiftBy,slideMatrix,step]
  · have hW := hCrops.2 j X Y hAdj
    have hEq := symbol_of_cropWitness hW v (fun i =>
      (show (a j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrops.1 j i).1).trans (hv i))
    have hSite : siteShiftBy v (fun i => slideMatrix a b i j) (step true) =
        (fun i => v i+((b j i:ℤ)-(a j i:ℤ))) := by
      funext i
      simp [siteShiftBy,slideMatrix,step]
    rwa [hSite]

theorem taggedTail_walk_transport {k D : ℕ} {A : Type*}
    {I : SlideAlphabets k} {N : ℕ} {f : TaggedCorridorTailProduct I N → Quadrant D → A}
    {a b' : Fin k → Quadrant D} (hCrops : TaggedCropWitnesses f a b')
    (j : Fin k) {X Y : TaggedCorridorTailProduct I N} {s : List Bool}
    (hWalk : Walk (taggedTailAdjacent j) s X Y) (v : IntSite D)
    (hv : ∀ m i, (cropBound N:ℤ) ≤ siteShiftBy v (fun i => slideMatrix a b' i j)
      (total (s.take m)) i) :
    let t : IntSite D := fun i => slideMatrix a b' i j
    f X (quadrantOfIntSite v) =
      f Y (quadrantOfIntSite (siteShiftBy v t (total s))) := by
  let t : IntSite D := fun i => slideMatrix a b' i j
  change _ = f Y (quadrantOfIntSite (siteShiftBy v t (total s)))
  induction hWalk generalizing v with
  | nil w =>
      have hz : siteShiftBy v t 0 = v := by
        funext i
        simp [siteShiftBy]
      rw [show total [] = 0 from rfl,hz]
  | @cons sign s X Y Z he hTail ih =>
      let w := siteShiftBy v t (step sign)
      have hStep0 (i : Fin D) : (cropBound N:ℤ) ≤ v i := by
        simpa [siteShiftBy,total] using hv 0 i
      have hOne := taggedTail_edge_transport hCrops j he v hStep0
      have hAdd (m : ℕ) : siteShiftBy w t (total (s.take m)) =
          siteShiftBy v t (total ((sign :: s).take (m+1))) := by
        funext i
        change v i + step sign*t i+total (s.take m)*t i =
          v i+(step sign+total (s.take m))*t i
        ring
      have hTailDeep (m : ℕ) (i : Fin D) :
          (cropBound N:ℤ) ≤ siteShiftBy w t (total (s.take m)) i := by
        rw [hAdd]
        exact hv (m+1) i
      have hLong := ih w hTailDeep
      change _ = f Y (quadrantOfIntSite w) at hOne
      rw [hOne,hLong]
      have hFull := hAdd s.length
      rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
      rw [hFull]

theorem taggedCorridorMacro_forward_transport {k D : ℕ} {A : Type*}
    {I : SlideAlphabets k} {N : ℕ} {f : TaggedCorridorTailProduct I N → Quadrant D → A}
    {b K : ℕ → ℕ} {a a' : Fin k → Quadrant D}
    (hCrops : TaggedCropWitnesses f a a') (hN : 1 ≤ N)
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : TaggedCorridorTailProduct I N} (hMove : taggedCorridorMacro c X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f X (quadrantOfIntSite v) =
      f Y
        (quadrantOfIntSite (v + slideMatInt (slideMatrix a a') c)) := by
  classical
  let T := slideMatrix a a'
  let s (m : ℕ) : IntSite D := v + slideMatInt T (prefixCoefficients c m)
  let w (m : ℕ) := mixTaggedCorridorTail X Y m
  have hT := slideMatrix_columns_bound hCrops.1
  have hCrop : cropBound N ≤ K N := (hBounds.2.2.1 N hN).2
  have hAll (m : ℕ) (hm : m ≤ k) :
      f X (quadrantOfIntSite v) =
        f (w m) (quadrantOfIntSite (s m)) := by
    induction m with
    | zero =>
      have hw : w 0 = X := by funext j; simp [w,mixTaggedCorridorTail]
      have hs : s 0 = v := by funext i; simp [s,slideMatInt,prefixCoefficients]
      rw [hw,hs]
    | succ m ih =>
      let j : Fin k := ⟨m,by omega⟩
      have hOther (j' : Fin k) (hj' : j' ≠ j) : w m j' = w (m+1) j' := by
        have hVal : j'.val ≠ m := fun h => hj' (Fin.ext h)
        have hIff : j'.val < m ↔ j'.val < m+1 := by omega
        simp [w,mixTaggedCorridorTail,hIff]
      have hMoves (n : {n : ℕ // N ≤ n}) : taggedPaddedMove (c j) (w m j n) (w (m+1) j n) := by
        simpa [w,mixTaggedCorridorTail,j] using hMove j n
      have hWalk := tagged_one_component_corridor hOther hMoves
      have hSite (z : ℤ) : siteShiftBy (s m) (fun i => T i j) z =
          v + slideMatInt T (prefixCoefficients c m + Pi.single j z) := by
        funext i
        rw [slideMatInt_add]
        simp only [siteShiftBy,s,Pi.add_apply,slideMatInt_single]
        ring
      have hDeep (r : ℕ) (i : Fin D) :
          (cropBound N : ℤ) ≤ siteShiftBy (s m) (fun i => slideMatrix a a' i j)
            (total ((unitSlideSigns (c j)).take r)) i := by
        rw [show (fun i => slideMatrix a a' i j) = (fun i => T i j) from rfl,hSite]
        let z := total ((unitSlideSigns (c j)).take r)
        let e := prefixCoefficients c m + Pi.single j z
        have hz := natAbs_total_unitSlideSigns_le (c j) r
        have he : coefficientNorm e ≤ coefficientNorm c := coefficientNorm_prefix_add_single c j z hz
        have hDisp : (slideMatInt T e i).natAbs ≤ K N :=
          (slideMatInt_natAbs_bound T (cropBound N) hT e i).trans
            ((Nat.mul_le_mul_left _ he).trans hCoefficient.2.2)
        change (cropBound N : ℤ) ≤ v i + slideMatInt T e i
        have := hv i
        omega
      have hEq := taggedTail_walk_transport hCrops j hWalk (s m) hDeep
      change _ = f (w (m+1))
        (quadrantOfIntSite (siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))))) at hEq
      have hEnd : siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))) = s (m+1) := by
        rw [total_unitSlideSigns,hSite,← prefixCoefficients_add_single c j]
      rw [hEnd] at hEq
      exact (ih (Nat.le_of_succ_le hm)).trans hEq
  have hw : w k = Y := by funext j; simp [w,mixTaggedCorridorTail,j.isLt]
  have hs : prefixCoefficients c k = c := by funext j; simp [prefixCoefficients,j.isLt]
  simpa only [hw,s,hs] using hAll k le_rfl

theorem taggedCorridorMacro_reverse {k N : ℕ} {I : SlideAlphabets k} {c : IntSite k}
    {X Y : TaggedCorridorTailProduct I N} (h : taggedCorridorMacro c X Y) : taggedCorridorMacro (-c) Y X := by
  intro j n
  have hw := (h j n).reverse
  simpa only [inverse_unitSlideSigns,Pi.neg_apply] using hw

theorem taggedCorridorMacro_edge_transport {k D : ℕ} {A : Type*}
    {I : SlideAlphabets k} {N : ℕ} {f : TaggedCorridorTailProduct I N → Quadrant D → A}
    {b K : ℕ → ℕ} {a a' : Fin k → Quadrant D}
    (hCrops : TaggedCropWitnesses f a a') (hN : 1 ≤ N)
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : TaggedCorridorTailProduct I N} {sgn : Bool} (hMove : oriented (taggedCorridorMacro c) sgn X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f X (quadrantOfIntSite v) =
      f Y
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (step sgn))) := by
  cases sgn
  · have hNeg : coefficientWithin (slideMatrix a a') N (K N) (-c) := by
      simpa [coefficientWithin,coefficientNorm_neg,slideMatInt_neg,Pi.neg_apply] using hCoefficient
    have hEq := taggedCorridorMacro_forward_transport hCrops hN hBounds (-c) hNeg (taggedCorridorMacro_reverse hMove) v hv
    rw [slideMatInt_neg] at hEq
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step false) =
        v + (-slideMatInt (slideMatrix a a') c) := by funext i; simp [siteShiftBy,step]
    rwa [hSite]
  · have hEq := taggedCorridorMacro_forward_transport hCrops hN hBounds c hCoefficient hMove v hv
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step true) =
        v + slideMatInt (slideMatrix a a') c := by funext i; simp [siteShiftBy,step]
    rwa [hSite]

theorem taggedCorridorMacro_walk_transport {k D : ℕ} {A : Type*}
    {I : SlideAlphabets k} {N : ℕ} {f : TaggedCorridorTailProduct I N → Quadrant D → A}
    {b K : ℕ → ℕ} {a a' : Fin k → Quadrant D}
    (hCrops : TaggedCropWitnesses f a a') (hN : 1 ≤ N)
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : TaggedCorridorTailProduct I N} {s : List Bool} (hWalk : Walk (taggedCorridorMacro c) s X Y)
    (v : IntSite D) (hv : ∀ m i, (2 * K N : ℤ) ≤
      siteShiftBy v (slideMatInt (slideMatrix a a') c) (total (s.take m)) i) :
    f X (quadrantOfIntSite v) =
      f Y
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (total s))) := by
  let t := slideMatInt (slideMatrix a a') c
  induction hWalk generalizing v with
  | nil w =>
    have hz : siteShiftBy v t 0 = v := by funext i; simp [siteShiftBy]
    rw [show total [] = 0 from rfl,hz]
  | @cons sign s X Y Z he hTail ih =>
    let w := siteShiftBy v t (step sign)
    have hStep0 (i : Fin D) : (2 * K N : ℤ) ≤ v i := by
      simpa [siteShiftBy,total] using hv 0 i
    have hOne := taggedCorridorMacro_edge_transport hCrops hN hBounds c hCoefficient he v hStep0
    have hAdd (m : ℕ) : siteShiftBy w t (total (s.take m)) =
        siteShiftBy v t (total ((sign :: s).take (m+1))) := by
      funext i
      change v i + step sign*t i+total (s.take m)*t i =
        v i+(step sign+total (s.take m))*t i
      ring
    have hTailDeep (m : ℕ) (i : Fin D) :
        (2 * K N : ℤ) ≤ siteShiftBy w t (total (s.take m)) i := by
      rw [hAdd]
      exact hv (m+1) i
    have hLong := ih w hTailDeep
    change _ = f Y (quadrantOfIntSite w) at hOne
    rw [hOne,hLong]
    have hFull := hAdd s.length
    rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
    rw [hFull]

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedTransport

-- BEGIN RETAINED MODULE ComparisonProof.SlidesRationalDensity
section





set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

def dotFinite {ι K : Type*} [Fintype ι] [CommRing K] (a x : ι → K) : K :=
  ∑ i, a i * x i

def castRatVector {ι : Type*} (a : ι → ℚ) : ι → ℝ := fun i => a i

theorem dotFinite_sub_smul {ι K : Type*} [Fintype ι] [CommRing K]
    (a x z : ι → K) (t : K) :
    dotFinite a (x - t • z) = dotFinite a x - t * dotFinite a z := by
  simp [dotFinite,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_left_comm]

theorem cast_dotFinite {ι : Type*} [Fintype ι] (a x : ι → ℚ) :
    ((dotFinite a x : ℚ) : ℝ) = dotFinite (castRatVector a) (castRatVector x) := by
  simp [dotFinite,castRatVector,Rat.cast_sum,Rat.cast_mul]

theorem continuous_dotFinite {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Continuous (dotFinite a) := by
  unfold dotFinite
  fun_prop

/-- Rational solutions are dense in the real solution space of finitely many
homogeneous equations over the rationals. The induction adds one equation
at a time and projects along a rational solution on which its row is nonzero. -/
theorem rationalSolutions_dense {ι ρ : Type*} [Fintype ι]
    (R : ρ → ι → ℚ) (rows : Finset ρ) {x : ι → ℝ}
    (hx : ∀ r ∈ rows, dotFinite (castRatVector (R r)) x = 0) :
    x ∈ closure (castRatVector '' {z | ∀ r ∈ rows, dotFinite (R r) z = 0}) := by
  classical
  induction rows using Finset.induction with
  | empty =>
    have hDense : DenseRange (castRatVector (ι := ι)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    simpa using hDense x
  | insert a s ha ih =>
    have hxOld : ∀ r ∈ s, dotFinite (castRatVector (R r)) x = 0 :=
      fun r hr => hx r (Finset.mem_insert_of_mem hr)
    have hxA := hx a (Finset.mem_insert_self a s)
    have hxClose := ih hxOld
    by_cases hPivot : ∃ z : ι → ℚ, (∀ r ∈ s, dotFinite (R r) z = 0) ∧ dotFinite (R a) z ≠ 0
    · obtain ⟨z,hz,hzA⟩ := hPivot
      let p (u : ι → ℚ) := u - (dotFinite (R a) u / dotFinite (R a) z) • z
      let q (u : ι → ℝ) :=
        u - (dotFinite (castRatVector (R a)) u / dotFinite (castRatVector (R a)) (castRatVector z)) •
          castRatVector z
      have hq : Continuous q := by
        exact continuous_id.sub (((continuous_dotFinite _).div_const _).smul continuous_const)
      have hFix : q x = x := by
        simp [q,hxA]
      have hCast (u : ι → ℚ) : castRatVector (p u) = q (castRatVector u) := by
        funext i
        simp only [p,q,castRatVector,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
          Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
        rw [cast_dotFinite,cast_dotFinite]
      have hImage : q '' (castRatVector '' {u | ∀ r ∈ s, dotFinite (R r) u = 0}) ⊆
          castRatVector '' {u | ∀ r ∈ insert a s, dotFinite (R r) u = 0} := by
        rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
        refine ⟨p u,?_,hCast u⟩
        intro r hra
        rw [show p u = u - (dotFinite (R a) u / dotFinite (R a) z) • z from rfl,dotFinite_sub_smul]
        rcases Finset.mem_insert.mp hra with rfl | hr
        · rw [div_mul_cancel₀ _ hzA,sub_self]
        · rw [hu r hr,hz r hr,mul_zero,sub_zero]
      rw [← hFix]
      exact closure_mono hImage (mem_closure_image hq.continuousAt hxClose)
    · refine closure_mono ?_ hxClose
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨u,?_,rfl⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · by_contra hn
        exact hPivot ⟨u,hu,hn⟩
      · exact hu r hr

theorem exists_rationalSolution_in_open {ι ρ : Type*} [Fintype ι]
    (R : ρ → ι → ℚ) (rows : Finset ρ) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ}
    (hx : ∀ r ∈ rows, dotFinite (castRatVector (R r)) x = 0) (hxU : x ∈ U) :
    ∃ z : ι → ℚ, (∀ r ∈ rows, dotFinite (R r) z = 0) ∧ castRatVector z ∈ U := by
  obtain ⟨_,⟨hmem,z,hz,rfl⟩⟩ :=
    (mem_closure_iff_nhds.mp (rationalSolutions_dense R rows hx)) U (hU.mem_nhds hxU)
  exact ⟨z,hz,hmem⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesRationalDensity

-- BEGIN RETAINED MODULE ComparisonProof.PeriodsBasic
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u



















































end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.PeriodsBasic

-- BEGIN RETAINED MODULE ComparisonProof.PeriodsRational
section






set_option autoImplicit false

open scoped BigOperators DirectSum

namespace HypersmoothCounterexamples.Comparisons

def rationalSite {d : ℕ} (x : Fin d → ℤ) : Fin d → ℚ := fun i => x i

@[simp] theorem rationalSite_zero {d : ℕ} :
    rationalSite (0 : Fin d → ℤ) = 0 := by
  funext i
  simp [rationalSite]





theorem exists_clearRationalSite {d : ℕ} (x : Fin d → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : Fin d → ℤ, (N : ℚ) • x = rationalSite z := by
  classical
  let N := ∏ i : Fin d, (x i).den
  have hpos : 0 < N := Finset.prod_pos fun i _ => (x i).den_pos
  have hdvd (i : Fin d) : (x i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using hdvd
  refine ⟨N, hpos, fun i => (x i).num * (k i : ℤ), ?_⟩
  funext i
  change (N : ℚ) * x i = (((x i).num * (k i : ℤ) : ℤ) : ℚ)
  have hden : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
  have hnum : x i * ((x i).den : ℚ) = (x i).num :=
    (eq_div_iff hden).mp (x i).num_div_den.symm
  rw [hk i]
  push_cast
  linear_combination (k i : ℚ) * hnum







/-- The finite torsion factor and the free integral coordinates of a period quotient. -/
structure PeriodLatticeModel (D r : ℕ) (P : AddSubgroup (Fin D → ℤ)) where
  Torsion : Type
  [group : AddCommGroup Torsion]
  [finite : Finite Torsion]
  map : (Fin D → ℤ) →+ (Fin r → ℤ) × Torsion
  surjective : Function.Surjective map
  mem_ker : ∀ z, map z = 0 ↔ z ∈ P

attribute [instance] PeriodLatticeModel.group PeriodLatticeModel.finite





end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.PeriodsRational

-- BEGIN RETAINED MODULE ComparisonProof.SlidesIntegerCone
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

def rationalRows {D k : ℕ} (T : SlideMatrix D k) : Fin D → Fin k → ℚ :=
  fun i j => T i j

theorem slideMatReal_dot {D k : ℕ} (T : SlideMatrix D k) (x : Fin k → ℝ) (i : Fin D) :
    slideMatReal T x i = dotFinite (castRatVector (rationalRows T i)) x := by
  simp [slideMatReal,dotFinite,castRatVector,rationalRows]

theorem slideMatInt_cast_of_scale {D k : ℕ} (T : SlideMatrix D k) (x : Fin k → ℚ)
    (m : ℕ) (c : IntSite k) (hc : (m : ℚ) • x = rationalSite c) (i : Fin D) :
    (slideMatInt T c i : ℚ) = (m : ℚ) * dotFinite (rationalRows T i) x := by
  have hcz (j : Fin k) : (c j : ℚ) = m * x j := (congrFun hc j).symm
  simp only [slideMatInt,Int.cast_sum,Int.cast_mul,hcz,dotFinite,rationalRows,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem exists_real_nonnegativeCoefficients {D k : ℕ} {T : SlideMatrix D k}
    (h : badSlideMatrix T) :
    ∃ c : Fin k → ℝ, c ≠ 0 ∧ ∀ i, 0 ≤ slideMatReal T c i := by
  rcases h with h | ⟨u,⟨c,rfl⟩,hu,hc⟩
  · have hKer : LinearMap.ker (slideLinearMap T) ≠ ⊥ :=
      fun hn => h (LinearMap.ker_eq_bot.mp hn)
    obtain ⟨c,hc,hne⟩ := (Submodule.ne_bot_iff _).mp hKer
    refine ⟨c,hne,fun i => ?_⟩
    have hzero : slideMatReal T c = 0 := LinearMap.mem_ker.mp hc
    simp [hzero]
  · refine ⟨c,fun h0 => hu ?_,hc⟩
    rw [h0]
    exact (slideLinearMap T).map_zero

theorem exists_integer_nonnegativeCoefficients {D k : ℕ} {T : SlideMatrix D k}
    (h : badSlideMatrix T) :
    ∃ c : IntSite k, c ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T c i := by
  classical
  obtain ⟨x,hx,hxT⟩ := exists_real_nonnegativeCoefficients h
  let zeros : Finset (Fin D) := Finset.univ.filter (fun i => slideMatReal T x i = 0)
  let pos : Finset (Fin D) := Finset.univ.filter (fun i => 0 < slideMatReal T x i)
  let U : Set (Fin k → ℝ) :=
    {0}ᶜ ∩ ⋂ i ∈ pos, {y | 0 < dotFinite (castRatVector (rationalRows T i)) y}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.inter <|
    isOpen_biInter_finset (fun i _ => isOpen_lt continuous_const (continuous_dotFinite _))
  have hxU : x ∈ U := by
    refine ⟨hx, mem_iInter₂.mpr fun i hi => ?_⟩
    simpa only [mem_setOf_eq, ← slideMatReal_dot] using (Finset.mem_filter.mp hi).2
  have hxKer (i : Fin D) (hi : i ∈ zeros) :
      dotFinite (castRatVector (rationalRows T i)) x = 0 := by
    rw [← slideMatReal_dot]
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨y,hyKer,hyU⟩ := exists_rationalSolution_in_open (rationalRows T) zeros hU hxKer hxU
  obtain ⟨m,hm,c,hc⟩ := exists_clearRationalSite y
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  refine ⟨c,fun hc0 => hyU.1 ?_,fun i => ?_⟩
  · have hy0 : y = 0 := by
      rw [hc0,rationalSite_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_left hmQ.ne'
    rw [hy0,mem_singleton_iff]
    funext j
    simp [castRatVector]
  · suffices hj : 0 ≤ dotFinite (rationalRows T i) y by
      have hiQ : 0 ≤ (slideMatInt T c i : ℚ) := by
        rw [slideMatInt_cast_of_scale T y m c hc]
        exact mul_nonneg hmQ.le hj
      exact_mod_cast hiQ
    by_cases hi : i ∈ zeros
    · simp [hyKer i hi]
    · have hpos : i ∈ pos := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,lt_of_le_of_ne (hxT i) ?_⟩
        exact fun hz => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.symm⟩)
      have hReal : 0 < dotFinite (castRatVector (rationalRows T i)) (castRatVector y) :=
        mem_iInter₂.mp hyU.2 i hpos
      rw [← cast_dotFinite] at hReal
      exact le_of_lt (by exact_mod_cast hReal)

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesIntegerCone

-- BEGIN RETAINED MODULE ComparisonProof.SlidesChartReal
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

noncomputable def liftSlideChart {D k : ℕ}
    (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (hW : Function.Injective (slideMatReal W))
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ) :=
  (LinearEquiv.ofInjective (slideLinearMap W) hW).symm.toLinearMap.comp
    ((slideLinearMap T).codRestrict (slideLinearMap W).range (fun c => hSub ⟨c,rfl⟩))

theorem liftSlideChart_displacement {D k : ℕ}
    (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (hW : Function.Injective (slideMatReal W))
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W)) (c : Fin k → ℝ) :
    slideMatReal W (liftSlideChart T W hW hSub c) = slideMatReal T c := by
  let e := LinearEquiv.ofInjective (slideLinearMap W) hW
  let x : (slideLinearMap W).range := ⟨slideMatReal T c,hSub ⟨c,rfl⟩⟩
  change (e (e.symm x)).val = x.val
  rw [e.apply_symm_apply]

theorem slideMatReal_nonnegative {D k : ℕ} (T : SlideMatrix D k)
    (hT : ∀ i j, 0 ≤ T i j) {x : Fin k → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∀ i, 0 ≤ slideMatReal T x i := fun i =>
  Finset.sum_nonneg (fun j _ => mul_nonneg (by exact_mod_cast hT i j) (hx j))

theorem exists_kernel_normal_of_injective {k : ℕ}
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L) :
    ∃ a : (Fin (k+1) → ℝ) →ₗ[ℝ] ℝ, L.range = a.ker := by
  have hR : Module.finrank ℝ L.range = k := by
    rw [LinearMap.finrank_range_of_inj hL,Module.finrank_fin_fun]
  have htop : L.range < ⊤ := by
    refine lt_of_le_of_ne le_top (fun h => ?_)
    rw [h,finrank_top,Module.finrank_fin_fun] at hR
    omega
  obtain ⟨a,ha,hle⟩ := L.range.exists_le_ker_of_lt_top htop
  refine ⟨a,Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  have hK := Module.Dual.finrank_ker_add_one_of_ne_zero ha
  rw [Module.finrank_fin_fun] at hK
  omega

theorem chart_signed_point {k : ℕ} (hk : 0 < k)
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L)
    (hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w = 0)
    (i : Fin (k+1)) :
    ∃ c : Fin k → ℝ, L c i < 0 ∧ ∀ h, h ≠ i → 0 < L c h := by
  classical
  obtain ⟨a,ha⟩ := exists_kernel_normal_of_injective L hL
  let e : Fin (k+1) → ℝ := Pi.single i 1
  let v : Fin (k+1) → ℝ := fun h => if h=i then 0 else 1
  have he : a e ≠ 0 := by
    intro hz
    have heRange : e ∈ L.range := ha.symm ▸ LinearMap.mem_ker.mpr hz
    have : e = 0 := hNo e heRange (fun h => by by_cases hi : h=i <;> simp [e,Pi.single_apply,hi])
    have hvalue : (1:ℝ) = 0 := by simpa [e] using congrFun this i
    norm_num at hvalue
  let r := -(a v) / a e
  let w := r • e + v
  have hw_i : w i = r := by simp [w,e,v]
  have hw_h (h : Fin (k+1)) (hh : h ≠ i) : w h = 1 := by
    simp [w,e,v,Pi.single_apply,hh]
  have hwRange : w ∈ L.range := by
    rw [ha,LinearMap.mem_ker,map_add,map_smul,smul_eq_mul]
    dsimp only [w,r]
    rw [div_mul_cancel₀ _ he,neg_add_cancel]
  have hwSign : w i < 0 := by
    by_contra hn
    push Not at hn
    have hwo : ∀ h, 0 ≤ w h := fun h => by
      by_cases hh : h=i
      · simpa [hh] using hn
      · rw [hw_h h hh]
        norm_num
    have h₀ : w = 0 := hNo w hwRange hwo
    let h : Fin (k+1) := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hne : h ≠ i := by
      intro H
      have hn := congrArg Fin.val H
      by_cases hi : i.val=0 <;> simp [h,hi] at hn <;> omega
    have hzero : (1 : ℝ) = 0 := (hw_h h hne).symm.trans (congrFun h₀ h)
    norm_num at hzero
  obtain ⟨c,hc⟩ := hwRange
  exact ⟨c,by rwa [hc],fun h hh => by rw [hc,hw_h h hh]; norm_num⟩

theorem chart_signed_point_marked {k : ℕ} (hk : 0 < k)
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L)
    (hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w = 0)
    (i : Fin (k+1)) (j : Fin k) :
    ∃ c : Fin k → ℝ, c j ≠ 0 ∧ L c i < 0 ∧ ∀ h, h ≠ i → 0 < L c h := by
  classical
  obtain ⟨c,hci,hch⟩ := chart_signed_point hk L hL hNo i
  by_cases hC : c j = 0
  · let p : ℝ → Fin k → ℝ := fun α => c + α • Pi.single j 1
    let S : Set ℝ := {α | L (p α) i < 0} ∩
      ⋂ h ∈ Finset.univ.erase i, {α | 0 < L (p α) h}
    have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
    have hLcont := L.continuous_of_finiteDimensional.comp hp
    have hcont (h : Fin (k+1)) : Continuous (fun α => L (p α) h) :=
      (continuous_apply h).comp hLcont
    have hS : IsOpen S := (isOpen_lt (hcont i) continuous_const).inter <|
      isOpen_biInter_finset (fun h _ => isOpen_lt continuous_const (hcont h))
    have h0 : (0:ℝ) ∈ S := by
      refine ⟨?_,mem_iInter₂.mpr fun h hh => ?_⟩
      · simpa [p] using hci
      · simpa [p] using hch h (Finset.ne_of_mem_erase hh)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds h0)
    have hInside : ε/2 ∈ S := hsub <| by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
      linarith
    refine ⟨p (ε/2),?_,hInside.1,fun h hh => mem_iInter₂.mp hInside.2 h (by simp [hh])⟩
    have hεne : ε/2 ≠ 0 := by positivity
    simpa [p,hC] using hεne
  · exact ⟨c,hC,hci,hch⟩

theorem exists_real_signedChart {D k : ℕ} (hk : 0 < k) (T : SlideMatrix D k)
    (hT : Function.Injective (slideMatReal T))
    (hOrthant : ∀ x ∈ range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0)
    (W : SlideMatrix D (k+1)) (hW : Function.Injective (slideMatReal W))
    (hWNonneg : ∀ i j, 0 ≤ W i j)
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W))
    (i : Fin (k+1)) (j : Fin k) :
    ∃ (c : Fin k → ℝ) (w : Fin (k+1) → ℝ), slideMatReal T c = slideMatReal W w ∧
      c j ≠ 0 ∧ w i < 0 ∧ (∀ h, h ≠ i → 0 < w h) := by
  let L := liftSlideChart T W hW hSub
  have hEq (c : Fin k → ℝ) : slideMatReal W (L c) = slideMatReal T c :=
    liftSlideChart_displacement T W hW hSub c
  have hL : Function.Injective L := fun x y h => hT ((hEq x).symm.trans ((congrArg _ h).trans (hEq y)))
  have hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w=0 := by
    rintro _ ⟨x,rfl⟩ hx
    apply hW
    rw [hEq,show slideMatReal W 0 = 0 by exact (slideLinearMap W).map_zero]
    exact hOrthant _ ⟨x,rfl⟩ (by rw [← hEq]; exact slideMatReal_nonnegative W hWNonneg hx)
  obtain ⟨c,hcj,hci,hch⟩ := chart_signed_point_marked hk L hL hNo i j
  exact ⟨c,L c,(hEq c).symm,hcj,hci,hch⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesChartReal

-- BEGIN RETAINED MODULE ComparisonProof.SlidesIntegerGeometry
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

theorem exists_commonDenominator {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ, ∀ j, (m : ℚ) * x j = (z j : ℚ) := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨m,hm,z,hz⟩ := exists_clearRationalSite (x ∘ e.symm)
  refine ⟨m,hm,z ∘ e,fun j => ?_⟩
  have h := congrFun hz (e j)
  simpa [Function.comp_def,rationalSite] using h

def chartRows {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1)) :
    Fin D → (Fin k ⊕ Fin (k+1)) → ℚ :=
  fun h => Sum.elim (rationalRows T h) (fun j => -rationalRows W h j)

theorem chartRows_dot {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (z : Fin k ⊕ Fin (k+1) → ℚ) (h : Fin D) :
    dotFinite (chartRows T W h) z =
      dotFinite (rationalRows T h) (z ∘ Sum.inl) -
      dotFinite (rationalRows W h) (z ∘ Sum.inr) := by
  simp [dotFinite,chartRows,Fintype.sum_sum_type,Function.comp_def,neg_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem chartRows_dot_real {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (z : Fin k ⊕ Fin (k+1) → ℝ) (h : Fin D) :
    dotFinite (castRatVector (chartRows T W h)) z =
      slideMatReal T (z ∘ Sum.inl) h - slideMatReal W (z ∘ Sum.inr) h := by
  simp [dotFinite,castRatVector,chartRows,rationalRows,Fintype.sum_sum_type,slideMatReal,
    Function.comp_def,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem exists_integer_signedChart {D k : ℕ} (hk : 0 < k) (T : SlideMatrix D k)
    (hT : Function.Injective (slideMatReal T))
    (hOrthant : ∀ x ∈ range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0)
    (W : SlideMatrix D (k+1)) (hW : Function.Injective (slideMatReal W))
    (hWNonneg : ∀ i j, 0 ≤ W i j)
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W))
    (i : Fin (k+1)) (j : Fin k) :
    ∃ (c : IntSite k) (w : IntSite (k+1)), slideMatInt T c = slideMatInt W w ∧
      c j ≠ 0 ∧ w i < 0 ∧ (∀ h, h ≠ i → 0 < w h) := by
  classical
  obtain ⟨c,w,hEq,hcj,hwi,hwh⟩ := exists_real_signedChart hk T hT hOrthant W hW hWNonneg hSub i j
  let x : Fin k ⊕ Fin (k+1) → ℝ := Sum.elim c w
  let U : Set (Fin k ⊕ Fin (k+1) → ℝ) :=
    ({z | z (Sum.inl j) ≠ 0} ∩ {z | z (Sum.inr i) < 0}) ∩
      ⋂ h ∈ Finset.univ.erase i, {z | 0 < z (Sum.inr h)}
  have hU : IsOpen U := ((isOpen_ne_fun (continuous_apply _) continuous_const).inter
      (isOpen_lt (continuous_apply _) continuous_const)).inter <|
    isOpen_biInter_finset (fun h _ => isOpen_lt continuous_const (continuous_apply _))
  have hxU : x ∈ U := ⟨⟨hcj,hwi⟩,
    mem_iInter₂.mpr fun h hh => hwh h (Finset.ne_of_mem_erase hh)⟩
  have hxEq (h : Fin D) (_ : h ∈ Finset.univ) :
      dotFinite (castRatVector (chartRows T W h)) x = 0 := by
    rw [chartRows_dot_real]
    exact sub_eq_zero.mpr (congrFun hEq h)
  obtain ⟨y,hy,hyU⟩ := exists_rationalSolution_in_open (chartRows T W) Finset.univ hU hxEq hxU
  obtain ⟨m,hm,z,hz⟩ := exists_commonDenominator y
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  let c₀ := z ∘ Sum.inl
  let w₀ := z ∘ Sum.inr
  have hLeft : (m : ℚ) • (y ∘ Sum.inl) = rationalSite c₀ := funext fun h => hz (Sum.inl h)
  have hRight : (m : ℚ) • (y ∘ Sum.inr) = rationalSite w₀ := funext fun h => hz (Sum.inr h)
  have hEqZ : slideMatInt T c₀ = slideMatInt W w₀ := by
    funext h
    have hRow := hy h (Finset.mem_univ h)
    rw [chartRows_dot,sub_eq_zero] at hRow
    have hQ : (slideMatInt T c₀ h : ℚ) = (slideMatInt W w₀ h : ℚ) := by
      rw [slideMatInt_cast_of_scale T _ m c₀ hLeft,slideMatInt_cast_of_scale W _ m w₀ hRight,hRow]
    exact_mod_cast hQ
  refine ⟨c₀,w₀,hEqZ,?_,?_,?_⟩
  · intro hj
    have hQ : y (Sum.inl j) ≠ 0 := by
      intro he
      exact hyU.1.1 (by simp [castRatVector,he])
    have hScale := hz (Sum.inl j)
    change (m : ℚ) * y (Sum.inl j) = (c₀ j : ℚ) at hScale
    rw [hj,Int.cast_zero] at hScale
    exact (mul_ne_zero hmQ.ne' hQ) hScale
  · have hi : castRatVector y (Sum.inr i) < 0 := hyU.1.2
    change ((y (Sum.inr i) : ℚ) : ℝ) < 0 at hi
    have hiQ : y (Sum.inr i) < 0 := by exact_mod_cast hi
    have hScale := hz (Sum.inr i)
    change (m : ℚ) * y (Sum.inr i) = (w₀ i : ℚ) at hScale
    have hQ : (w₀ i : ℚ) < 0 := hScale ▸ mul_neg_of_pos_of_neg hmQ hiQ
    exact_mod_cast hQ
  · intro h hh
    have hi : 0 < castRatVector y (Sum.inr h) := mem_iInter₂.mp hyU.2 h (by simp [hh])
    change 0 < ((y (Sum.inr h) : ℚ) : ℝ) at hi
    have hiQ : 0 < y (Sum.inr h) := by exact_mod_cast hi
    have hScale := hz (Sum.inr h)
    change (m : ℚ) * y (Sum.inr h) = (w₀ h : ℚ) at hScale
    have hQ : 0 < (w₀ h : ℚ) := hScale ▸ mul_pos hmQ hiQ
    exact_mod_cast hQ



end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesIntegerGeometry

-- BEGIN RETAINED MODULE ComparisonProof.SlidesBudgets
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev BoundedSlideMatrices (D k J : ℕ) :=
  {T : SlideMatrix D k // ∀ i j, (T i j).natAbs ≤ J}

instance boundedSlideMatrices_finite (D k J : ℕ) : Finite (BoundedSlideMatrices D k J) := by
  let f (T : BoundedSlideMatrices D k J) (i : Fin D) (j : Fin k) : Fin (2*J+1) :=
    ⟨(T.val i j+J).toNat,by have := T.property i j; omega⟩
  apply Finite.of_injective f
  intro T W h
  apply Subtype.ext
  funext i j
  have hval := congrArg Fin.val (congrFun (congrFun h i) j)
  change (T.val i j+J).toNat = (W.val i j+J).toNat at hval
  have hT := T.property i j
  have hW := W.property i j
  omega

def slideWitnessCost {D k : ℕ} (T : SlideMatrix D k) (n : ℕ) (c : IntSite k) : ℕ :=
  coefficientNorm c + cropBound n * coefficientNorm c + ∑ i, (slideMatInt T c i).natAbs

theorem coefficientWithin_of_cost {D k : ℕ} (T : SlideMatrix D k) (n L : ℕ) (c : IntSite k)
    (hc : slideWitnessCost T n c ≤ L) :
    coefficientWithin T n L c := by
  unfold slideWitnessCost at hc
  refine ⟨by omega,fun i => ?_,by omega⟩
  have hi : (slideMatInt T c i).natAbs ≤ ∑ j, (slideMatInt T c j).natAbs :=
    Finset.single_le_sum (f := fun i => (slideMatInt T c i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

noncomputable def slideWitnessBudget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) (n : ℕ) : ℕ := by
  letI := Fintype.ofFinite (BoundedSlideMatrices D k (cropBound n))
  exact Finset.univ.sup
    (fun p : BoundedSlideMatrices D k (cropBound n) × ι => slideWitnessCost p.1.val n (witness p.1.val p.2))

theorem slideWitnessCost_le_budget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) (n : ℕ) (T : SlideMatrix D k)
    (hT : ∀ i j, (T i j).natAbs ≤ cropBound n) (i : ι) :
    slideWitnessCost T n (witness T i) ≤ slideWitnessBudget witness n := by
  unfold slideWitnessBudget
  exact Finset.le_sup (f := fun p : BoundedSlideMatrices D k (cropBound n) × ι =>
    slideWitnessCost p.1.val n (witness p.1.val p.2))
    (Finset.mem_univ (⟨T,hT⟩,i))

theorem exists_slideBudget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧
      ∀ n ≥ 1, ∀ T : SlideMatrix D k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
        ∀ i : ι, coefficientWithin T n (K n) (witness T i) := by
  let K : ℕ → ℕ := Nat.rec 1 fun n val => max val (max (cropBound (n+1)) (slideWitnessBudget witness (n+1)))
  let r (n : ℕ) := slidePeak (n+1) + (n+1) + 2
  let b (n : ℕ) := 20 * r n * (K n+1) + 10 * (slideLength n+1)
  have hMon : Monotone K := monotone_nat_of_le_succ fun n =>
    show K n ≤ max (K n) _ from le_max_left _ _
  have hBound (n : ℕ) (hn : 1 ≤ n) :
      cropBound n ≤ K n ∧ slideWitnessBudget witness n ≤ K n := by
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨b,K,⟨hMon,rfl,fun n hn => ⟨hMon (Nat.zero_le _),(hBound n hn).1⟩,fun n => le_rfl⟩,?_,?_⟩
  · intro n
    change r n ≤ 2 * b n + 1
    calc
      r n ≤ 20 * r n := by omega
      _ ≤ 20 * r n * (K n+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ b n := Nat.le_add_right _ _
      _ ≤ 2 * b n + 1 := by omega
  · intro n hn T hT i
    exact coefficientWithin_of_cost T n (K n) _
      ((slideWitnessCost_le_budget witness n T hT i).trans (hBound n hn).2)



end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesBudgets

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTransport
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof









end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTransport

-- BEGIN RETAINED MODULE ComparisonProof.SlidesBoundary
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def slideIdentity (D : ℕ) : SlideMatrix D D := fun i j => if i=j then 1 else 0

theorem slideMatInt_identity {D : ℕ} (c : IntSite D) :
    slideMatInt (slideIdentity D) c = c := by
  funext i
  unfold slideMatInt
  rw [Finset.sum_eq_single i]
  · simp [slideIdentity]
  · intro j _ hj
    simp [slideIdentity,Ne.symm hj]
  · simp

theorem slideMatReal_identity {D : ℕ} (c : Fin D → ℝ) :
    slideMatReal (slideIdentity D) c = c := by
  funext i
  unfold slideMatReal
  rw [Finset.sum_eq_single i]
  · simp [slideIdentity]
  · intro j _ hj
    simp [slideIdentity,Ne.symm hj]
  · simp

def goodSlideMatrix {D k : ℕ} (T : SlideMatrix D k) : Prop :=
  Function.Injective (slideMatReal T) ∧
    ∀ x ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0

theorem exists_integer_signedIdentity {k : ℕ} (hk : 0 < k) {T : SlideMatrix (k+1) k}
    (hT : goodSlideMatrix T) (i : Fin (k+1)) :
    ∃ c : IntSite k, c ⟨0,hk⟩ ≠ 0 ∧ slideMatInt T c i < 0 ∧
      (∀ h, h ≠ i → 0 < slideMatInt T c h) := by
  let W := slideIdentity (k+1)
  have hW : Function.Injective (slideMatReal W) := fun x y h => by
    simpa [W,slideMatReal_identity] using h
  have hPos (h j : Fin (k+1)) : 0 ≤ W h j := by
    simp only [W,slideIdentity]
    split <;> omega
  have hSub : Set.range (slideMatReal T) ⊆ Set.range (slideMatReal W) :=
    fun x _ => ⟨x,slideMatReal_identity x⟩
  obtain ⟨c,w,hEq,hc,hi,hh⟩ := exists_integer_signedChart hk T hT.1 hT.2 W hW hPos hSub i ⟨0,hk⟩
  rw [show slideMatInt W w = w from slideMatInt_identity w] at hEq
  exact ⟨c,hc,by rwa [hEq],by rwa [hEq]⟩

def signedIdentityChoicesFit {k : ℕ} (hk : 0 < k) (K : ℕ → ℕ) : Prop :=
  ∀ n ≥ 1, ∀ T : SlideMatrix (k+1) k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
    goodSlideMatrix T → ∀ i : Fin (k+1),
    ∃ c : IntSite k, c ⟨0,hk⟩ ≠ 0 ∧
      slideMatInt T c i < 0 ∧ (∀ h, h ≠ i → 0 < slideMatInt T c h) ∧
      coefficientWithin T n (K n) c

theorem exists_signedIdentityChoices {k : ℕ} (hk : 0 < k) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧
      nonnegativeChoicesFit (k+1) k K ∧ signedIdentityChoicesFit hk K := by
  classical
  let c (T : SlideMatrix (k+1) k) (p : Option (Fin (k+1))) : IntSite k := match p with
    | none => if h : badSlideMatrix T then (exists_integer_nonnegativeCoefficients h).choose else 0
    | some i => if h : goodSlideMatrix T then (exists_integer_signedIdentity hk h i).choose else 0
  obtain ⟨b,K,hBounds,hRanks,hFit⟩ := exists_slideBudget c
  refine ⟨b,K,hBounds,hRanks,?_,?_⟩
  · intro n hn T hT hbad
    have hc : c T none ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T (c T none) i := by
      simpa [c,hbad] using (exists_integer_nonnegativeCoefficients hbad).choose_spec
    exact ⟨c T none,hc.1,hc.2,hFit n hn T hT none⟩
  · intro n hn T hT hg i
    have hc : c T (some i) ⟨0,hk⟩ ≠ 0 ∧ slideMatInt T (c T (some i)) i < 0 ∧
        (∀ h, h ≠ i → 0 < slideMatInt T (c T (some i)) h) := by
      simpa [c,hg] using (exists_integer_signedIdentity hk hg i).choose_spec
    exact ⟨c T (some i),hc.1,hc.2.1,hc.2.2,hFit n hn T hT (some i)⟩

def slideHeight (K : ℕ → ℕ) (l : ℕ) : ℕ :=
  (slidePeak (l+1)+5)*(K l+1)+l

theorem slideHeight_monotone {K : ℕ → ℕ} (hK : Monotone K) :
    Monotone (slideHeight K) := by
  intro l m hl
  unfold slideHeight
  gcongr
  · exact slidePeak_monotone (Nat.add_le_add_right hl _)
  · exact hK hl

theorem slideHeight_self_le (K : ℕ → ℕ) (l : ℕ) : l ≤ slideHeight K l :=
  Nat.le_add_left _ _

theorem boundary_shell_for_site {D N : ℕ} {K : ℕ → ℕ} (hK : Monotone K)
    (v : Quadrant D) (i : Fin D) (hmax : ∀ h, v h ≤ v i) (hvi : slideHeight K N < v i) :
    ∃ l > N, (∀ h, v h + K N ≤ slideHeight K l) ∧
      (slidePeak l+3)*K N < v i := by
  let P (l : ℕ) : Prop := v i+K N ≤ slideHeight K l
  have hP : ∃ l, P l := ⟨v i+K N,slideHeight_self_le K _⟩
  let l := Nat.find hP
  have hL : P l := Nat.find_spec hP
  have hl : N < l := by
    by_contra h
    have h' := slideHeight_monotone hK (show l ≤ N by omega)
    unfold P at hL
    omega
  have hlPrev : l-1 < l := by omega
  have hPrev : ¬ P (l-1) := Nat.find_min hP hlPrev
  have hPrevLower : (slidePeak l+3)*K N + K N ≤ slideHeight K (l-1) := by
    have hKn : K N ≤ K (l-1) := hK (by omega)
    unfold slideHeight
    rw [show l-1+1 = l by omega]
    calc
      (slidePeak l+3)*K N + K N = (slidePeak l+4)*K N := by ring
      _ ≤ (slidePeak l+5)*(K (l-1)+1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  unfold P at hPrev hL
  refine ⟨l,hl,fun h => (Nat.add_le_add_right (hmax h) _).trans hL,by omega⟩

theorem boundaryCorridor_deep {D N l : ℕ} {K : ℕ → ℕ}
    (hl : N ≤ l) (v : Quadrant D) (i : Fin D) (t : IntSite D)
    (hv : ∀ h, 2*K N ≤ v h)
    (hi : (slidePeak l+3)*K N < v i)
    (hT : ∀ h, (t h).natAbs ≤ K N)
    (hPos : ∀ h, h ≠ i → 0 < t h) :
    ∀ m h, (2*K N:ℤ) ≤ siteShiftBy (fun h => (v h:ℤ)) t (total ((slideSigns N l).take m)) h := by
  intro m h
  set z := total ((slideSigns N l).take m)
  obtain ⟨hz,hzP⟩ := prefix_slideSigns hl m
  change 0 ≤ z at hz
  change z ≤ (slidePeak l:ℤ) at hzP
  change (2*K N:ℤ) ≤ (v h:ℤ) + z*t h
  have hvZ : (2*K N:ℤ) ≤ v h := by exact_mod_cast hv h
  by_cases hh : h=i
  · subst h
    have hTi := hT i
    have hNeg : -(K N : ℤ) ≤ t i := by omega
    have hKZ : (0:ℤ) ≤ K N := by positivity
    have hmul : -(slidePeak l:ℤ)*(K N:ℤ) ≤ z*t i := by
      calc
        -(slidePeak l:ℤ)*(K N:ℤ) ≤ z * -(K N:ℤ) := by
          have := mul_le_mul_of_nonneg_right hzP hKZ
          linarith only [this,neg_mul (slidePeak l:ℤ) (K N:ℤ),mul_neg z (K N:ℤ)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hNeg hz
    have hiZ : ((slidePeak l:ℤ)+3)*(K N:ℤ) < v i := by exact_mod_cast hi
    nlinarith only [hmul,hiZ,hKZ]
  · exact hvZ.trans (le_add_of_nonneg_right (mul_nonneg hz (hPos h hh).le))

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesBoundary

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedCollapse
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def taggedReferenceTail {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (τ : ℕ → Cantor) :
    TaggedCorridorTailProduct I N := fun j n =>
  tagPaddedWord τ (corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) false false)

def TaggedFiniteReading {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    (f : TaggedCorridorTailProduct I N → Quadrant D → A) (Q depth : ℕ → ℕ) : Prop :=
  ∀ l (X Y : TaggedCorridorTailProduct I N),
    (∀ j n, (X j n).1 = (Y j n).1) →
    (∀ j n q p, p < depth l → (X j n).2 q p = (Y j n).2 q p) →
    ∀ v : Quadrant D, (∀ h, v h ≤ Q l) → f X v = f Y v

def TailTagsAgree {k N : ℕ} (I : SlideAlphabets k) (b depth : ℕ → ℕ)
    (j₀ : Fin k) (τ δ : ℕ → Cantor) : Prop :=
  (∀ n ≥ N, ∀ j m, m ∈ I n j →
    (j ≠ j₀ ∨ alphabetRank (I n j) m ≠ b n+4*(n/2)) → τ m = δ m) ∧
  ∀ n ≥ N, ∀ j m, m ∈ I n j → ∀ p < depth n, τ m p = δ m p

theorem exists_boundaryCoefficients {k N : ℕ} (hk : 0 < k) (hN : 1 ≤ N)
    {K : ℕ → ℕ} (hChoices : nonnegativeChoicesFit (k+1) k K)
    (hSigned : signedIdentityChoicesFit hk K)
    (T : SlideMatrix (k+1) k) (hT : ∀ i j, (T i j).natAbs ≤ cropBound N) :
    ∃ j : Fin k, ∀ i : Fin (k+1), ∃ c : IntSite k, c j ≠ 0 ∧
      coefficientWithin T N (K N) c ∧
      ((∀ h, 0 ≤ slideMatInt T c h) ∨ ∀ h, h ≠ i → 0 < slideMatInt T c h) := by
  classical
  by_cases hbad : badSlideMatrix T
  · obtain ⟨c,hc,hpos,hfit⟩ := hChoices N hN T hT hbad
    have hex : ∃ j, c j ≠ 0 := by
      by_contra! hn
      apply hc
      funext j
      exact hn j
    obtain ⟨j,hj⟩ := hex
    exact ⟨j,fun _ => ⟨c,hj,hfit,Or.inl hpos⟩⟩
  · have hGood : goodSlideMatrix T := by
      refine ⟨not_not.mp (fun h => hbad (Or.inl h)),?_⟩
      intro x hx hpos
      by_contra h
      exact hbad (Or.inr ⟨x,hx,h,hpos⟩)
    exact ⟨⟨0,hk⟩,fun i => by
      obtain ⟨c,hc,_hi,hh,hfit⟩ := hSigned N hN T hT hGood i
      exact ⟨c,hc,hfit,Or.inr hh⟩⟩

theorem taggedCorridor_agreeingEnd {k N l : ℕ} {I : SlideAlphabets k} {b K depth : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (hDepth : Monotone depth) (hl : N ≤ l) (c : IntSite k)
    (hc : coefficientNorm c ≤ K N) (j₀ : Fin k) (hj₀ : c j₀ ≠ 0)
    (τ δ : ℕ → Cantor) (hAgree : TailTagsAgree (N := N) I b depth j₀ τ δ) :
    ∃ X Y : TaggedCorridorTailProduct I N,
      Walk (taggedCorridorMacro c) (slideSigns N l) (taggedReferenceTail hI hBounds δ) X ∧
      Walk (taggedCorridorMacro c) (slideSigns N l) (taggedReferenceTail hI hBounds τ) Y ∧
      (∀ j n, (X j n).1 = (Y j n).1) ∧
      (∀ j n q p, p < depth l → (X j n).2 q p = (Y j n).2 q p) := by
  classical
  have absCoeff (j : Fin k) (n : {n : ℕ // N ≤ n}) :
      -(K n.val:ℤ) ≤ c j ∧ c j ≤ K n.val := by
    have hj : (c j).natAbs ≤ coefficientNorm c := Finset.single_le_sum
      (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have := hj.trans (hc.trans (hBounds.1 n.property))
    omega
  choose W hW using fun (j : Fin k) (n : {n : ℕ // N ≤ n}) =>
    taggedCorridor_shell hBounds n.property (I n.val j) (hI.1 n.val j)
      (c j) (absCoeff j n) l hl
  let X : TaggedCorridorTailProduct I N := fun j n => tagPaddedWord δ (W j n)
  let Y : TaggedCorridorTailProduct I N := fun j n =>
    tagPaddedWord (if n.val<l then δ else τ) (W j n)
  refine ⟨X,Y,Walk.pi (fun j => Walk.pi fun n => ?_),
    Walk.pi (fun j => Walk.pi fun n => ?_),fun _ _ => rfl,?_⟩
  · have h := hW j n δ δ (by simp) (by simp)
    have he : (if n.val<l then δ else δ) = δ := by split <;> rfl
    simpa only [he] using h
  · exact hW j n τ δ
      (fun m hm hrank => hAgree.1 n.val n.property j m hm (Or.inr hrank))
      (fun h0 m hm => hAgree.1 n.val n.property j m hm
        (Or.inl (fun he => hj₀ (he ▸ h0))))
  · intro j n q p hp
    by_cases hn : n.val<l
    · simp [X,Y,hn]
    · simp only [X,Y,if_neg hn,tagPaddedWord,Function.comp_apply]
      exact (hAgree.2 n.val n.property j _ ((W j n).val.property.2 q) _
        (hp.trans_le (hDepth (Nat.le_of_not_gt hn)))).symm

theorem tagged_reference_collapse {k N : ℕ} (hk : 0 < k) (hN : 1 ≤ N)
    {A : Type*} {I : SlideAlphabets k} {b K depth : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (hChoices : nonnegativeChoicesFit (k+1) k K)
    (hSigned : signedIdentityChoicesFit hk K)
    {f : TaggedCorridorTailProduct I N → Quadrant (k+1) → A} {a a' : Fin k → Quadrant (k+1)}
    (hCrops : TaggedCropWitnesses f a a') (hRead : TaggedFiniteReading f (slideHeight K) depth)
    (hDepth : Monotone depth) :
    ∃ j₀ : Fin k, ∃ crop : Quadrant (k+1), ∀ τ δ : ℕ → Cantor,
      TailTagsAgree (N := N) I b depth j₀ τ δ →
        forward crop (f (taggedReferenceTail hI hBounds τ)) =
          forward crop (f (taggedReferenceTail hI hBounds δ)) := by
  classical
  let T := slideMatrix a a'
  obtain ⟨j₀,hSelection⟩ := exists_boundaryCoefficients hk hN hChoices hSigned T
    (slideMatrix_columns_bound hCrops.1)
  let Q := slideHeight K
  let threshold := 2*K N+Q N+1
  refine ⟨j₀,fun _ => threshold,fun τ δ hAgree => ?_⟩
  have hEq (v : Quadrant (k+1)) (hv : ∀ h, threshold ≤ v h) :
      f (taggedReferenceTail hI hBounds τ) v = f (taggedReferenceTail hI hBounds δ) v := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v
      ⟨(0 : Fin (k+1)),Finset.mem_univ _⟩
    have hvi : Q N < v i := by have := hv i; unfold threshold at this; omega
    obtain ⟨l,hl,hSmall,hLarge⟩ := boundary_shell_for_site hBounds.1 v i
      (fun h => hi h (Finset.mem_univ _)) hvi
    obtain ⟨c,hcj,hcFit,hSigns⟩ := hSelection i
    let t := slideMatInt T c
    let vZ : IntSite (k+1) := fun h => v h
    let w := quadrantOfIntSite (vZ+t)
    have hAll (h : Fin (k+1)) : 2*K N ≤ v h := by
      have := hv h
      unfold threshold at this
      omega
    have hZ : ∀ m h, (2*K N:ℤ) ≤ siteShiftBy vZ t (total ((slideSigns N l).take m)) h := by
      rcases hSigns with hPos | hOther
      · intro m h
        have ht : 0 ≤ t h := hPos h
        have hvZ : (2*K N:ℤ) ≤ v h := by exact_mod_cast hAll h
        exact hvZ.trans (le_add_of_nonneg_right (mul_nonneg (prefix_slideSigns hl.le m).1 ht))
      · exact boundaryCorridor_deep hl.le v i t hAll hLarge hcFit.2.1 hOther
    obtain ⟨X,Y,hX,hY,hWord,hTag⟩ := taggedCorridor_agreeingEnd
      hI hBounds hDepth hl.le c hcFit.1 j₀ hcj τ δ hAgree
    have hx := taggedCorridorMacro_walk_transport hCrops hN hBounds c hcFit hX vZ hZ
    have hy := taggedCorridorMacro_walk_transport hCrops hN hBounds c hcFit hY vZ hZ
    have hEnd : siteShiftBy vZ t (total (slideSigns N l)) = vZ+t := by
      funext h
      simp [siteShiftBy,total_slideSigns]
    have hId : quadrantOfIntSite vZ = v := by
      funext h
      simp [quadrantOfIntSite,vZ]
    rw [hId,hEnd] at hx hy
    have hBound (h : Fin (k+1)) : w h ≤ Q l := by
      change ((v h:ℤ)+t h).toNat ≤ Q l
      have hb : (t h).natAbs ≤ K N := hcFit.2.1 h
      have hs : v h + K N ≤ Q l := hSmall h
      omega
    exact hy.trans ((hRead l X Y hWord hTag w hBound).symm.trans hx.symm)
  funext v
  exact hEq _ (fun i => by change threshold ≤ v i+threshold; omega)

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedCollapse

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedPrefix
section



set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem exists_uniform_word_tag_prefix {W : ℕ → Type*}
    [∀ n, TopologicalSpace (W n)] [∀ n, CompactSpace (W n)]
    {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {g : (∀ n, W n) × (ℕ → Cantor) → A} (hg : Continuous g) :
    ∃ N D : ℕ, ∀ (w w' : ∀ n, W n) (r r' : ℕ → Cantor),
      (∀ n < N, w n = w' n) → (∀ m p, p < D → r m p = r' m p) →
      g (w,r) = g (w',r') := by
  classical
  let FG := (∀ n, W n) × ((ℕ × ℕ) → Bool)
  let enc (z : FG) : (∀ n, W n) × (ℕ → Cantor) := (z.1,fun m p => z.2 (m,p))
  have henc : Continuous enc := continuous_fst.prodMk <|
    continuous_pi fun m => continuous_pi fun p => (continuous_apply (m,p)).comp continuous_snd
  let G := g ∘ enc
  have hG : Continuous G := hg.comp henc
  have h (x : FG) :
      ∃ (S : Finset ℕ) (T : Finset (ℕ × ℕ)) (U : ∀ n, Set (W n))
        (V : ℕ × ℕ → Set Bool),
        (∀ n ∈ S, IsOpen (U n) ∧ x.1 n ∈ U n) ∧
        (∀ p ∈ T, IsOpen (V p) ∧ x.2 p ∈ V p) ∧
        ((S:Set ℕ).pi U) ×ˢ ((T:Set (ℕ × ℕ)).pi V) ⊆ {z | G z = G x} := by
    obtain ⟨U₀,V₀,hU₀,hV₀,hxU,hxV,hsub⟩ :=
      isOpen_prod_iff.mp ((isOpen_discrete ({G x}:Set A)).preimage hG) x.1 x.2 (by simp)
    obtain ⟨S,U,hU,hS⟩ := isOpen_pi_iff.mp hU₀ x.1 hxU
    obtain ⟨T,V,hV,hT⟩ := isOpen_pi_iff.mp hV₀ x.2 hxV
    refine ⟨S,T,U,V,hU,hV,fun z hz => ?_⟩
    simpa using hsub ⟨hS hz.1,hT hz.2⟩
  choose S T U V hU hV hSub using h
  let R (x : FG) := ((S x : Set ℕ).pi (U x)) ×ˢ ((T x : Set (ℕ × ℕ)).pi (V x))
  have hOpen (x : FG) : IsOpen (R x) :=
    (isOpen_set_pi (S x).finite_toSet (fun n hn => (hU x n hn).1)).prod
      (isOpen_set_pi (T x).finite_toSet (fun p hp => (hV x p hp).1))
  have hCover : (univ : Set FG) ⊆ ⋃ x, R x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,⟨fun n hn => (hU x n hn).2,fun p hp => (hV x p hp).2⟩⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover R hOpen hCover
  let N := J.sup (fun x => (S x).sup id) + 1
  let D := J.sup (fun x => (T x).sup Prod.snd) + 1
  refine ⟨N,D,fun w w' r r' hw hr => ?_⟩
  let x : FG := (w,fun p => r p.1 p.2)
  let y : FG := (w',fun p => r' p.1 p.2)
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ (show x ∈ univ from mem_univ _))
  obtain ⟨hzJ,hxz⟩ := mem_iUnion.mp hz
  have hyz : y ∈ R z := by
    constructor
    · intro n hn
      have hle := (Finset.le_sup (f := id) hn).trans (Finset.le_sup (f := fun x => (S x).sup id) hzJ)
      change w' n ∈ U z n
      rw [← hw n (Nat.lt_succ_of_le hle)]
      exact hxz.1 n hn
    · intro p hp
      have hle := (Finset.le_sup (f := Prod.snd) hp).trans
        (Finset.le_sup (f := fun x => (T x).sup Prod.snd) hzJ)
      change r' p.1 p.2 ∈ V z p
      rw [← hr p.1 p.2 (Nat.lt_succ_of_le hle)]
      exact hxz.2 p hp
  exact (hSub z hxz).trans (hSub z hyz).symm

theorem exists_uniform_box_tag_depth {k D : ℕ} {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {I : SlideAlphabets k} (Q : ℕ → ℕ)
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (hg : ∀ v, Continuous (fun z => g z v)) :
    ∃ depth : ℕ → ℕ, Monotone depth ∧
      ∀ l (w : PackedSlideBox I none) (r r' : ℕ → Cantor),
        (∀ m p, p < depth l → r m p = r' m p) →
        ∀ v : Quadrant D, (∀ h, v h ≤ Q l) → g (w,r) v = g (w,r') v := by
  classical
  letI (n : ℕ) (j : Fin k) : Finite (IncreasingWord (I n j) (markedWidth none n j)) :=
    increasingWord_finite _ _
  letI (n : ℕ) (j : Fin k) : CompactSpace (IncreasingWord (I n j) (markedWidth none n j)) :=
    Finite.compactSpace
  choose N δ hδ using fun v => exists_uniform_word_tag_prefix (hg v)
  let B (l : ℕ) := (Finset.univ : Finset (Fin D → Fin (Q l+1))).sup
    (fun v => δ (fun h => (v h).val))
  let depth (l : ℕ) := (Finset.range (l+1)).sup B
  have hMon : Monotone depth := fun l r h => Finset.sup_mono (Finset.range_mono (by omega))
  refine ⟨depth,hMon,fun l w r r' hr v hv => ?_⟩
  let u (h : Fin D) : Fin (Q l+1) := ⟨v h,by have := hv h; omega⟩
  have hB : δ v ≤ B l := Finset.le_sup (f := fun s : Fin D → Fin (Q l+1) =>
    δ (fun h => (s h).val)) (Finset.mem_univ u)
  have hdep : B l ≤ depth l := Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega))
  exact hδ v w w r r' (fun _ _ => rfl) (fun m p hp => hr m p (hp.trans_le (hB.trans hdep)))

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedPrefix

-- BEGIN RETAINED MODULE ComparisonProof.SlidesReading
section


set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons





end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesReading

-- BEGIN RETAINED MODULE ComparisonProof.SlidesJoin
section



set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem alphabetRank_strictMonoOn (I : Finset ℕ) :
    StrictMonoOn (alphabetRank I) (I : Set ℕ) := by
  intro a ha b hb h
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I ha
  obtain ⟨s,rfl⟩ := rankLetter_surjOn I hb
  rw [alphabetRank_rankLetter,alphabetRank_rankLetter]
  exact (rankLetter_strictMono I).lt_iff_lt.mp h

def wordOfTester {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (hx : x ∈ slideBox I) (n : ℕ) (j : Fin k) : IncreasingWord (I n j) (n+1) :=
  ⟨shellWord (x j) n,shellWord_strictMono _ _,hx n j⟩

theorem paddedSlide_overlap_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {j : Fin k}
    {x y : TesterSpace k} (hN : 1 ≤ N) (h : paddedSlide I N j x y)
    (n : ℕ) (hn : N ≤ n) :
    Overlap (wordOfTester h.1 n j) (wordOfTester h.2.1 n j) := by
  constructor
  · intro i t hit
    have hi : i.val < n := by have := t.isLt; omega
    have eq := h.2.2.1.2.2 n hn (⟨i.val,hi⟩ : Fin n)
    change shellWord (x j) n _ = shellWord (y j) n _
    convert eq using 2
    exact Fin.ext hit.symm
  · intro i hi
    have hn' : 0 < n := by omega
    let q : Fin n := ⟨n-1,by omega⟩
    have eq := h.2.2.1.2.2 n hn q
    have hq : q.succ = i := Fin.ext (by dsimp [q]; omega)
    change shellWord (x j) n i < shellWord (y j) n i
    rw [← hq,eq]
    exact shellWord_strictMono (y j) n (by change q.val < q.val + 1; omega)

def joinedWord {I : Finset ℕ} {r : ℕ} (hr : 0 < r) {u v : IncreasingWord I r}
    (h : Overlap u v) : IncreasingWord I (r+1) where
  val := fun i => if hi : i.val < r then u.val ⟨i.val,hi⟩ else v.val ⟨r-1,by omega⟩
  property := by
    constructor
    · intro i j hij
      have hj := j.isLt
      have hlt : i.val < j.val := hij
      by_cases hjr : j.val < r
      · simp only [dif_pos (hlt.trans hjr),dif_pos hjr]
        exact u.property.1 hlt
      · have hi : i.val < r := by omega
        simp only [dif_pos hi,dif_neg hjr]
        let last : Fin r := ⟨r-1,by omega⟩
        have hile : (⟨i.val,hi⟩ : Fin r) ≤ last := by
          change i.val ≤ r-1
          omega
        exact (u.property.1.monotone hile).trans_lt (h.2 last (by change r-1+1=r; omega))
    · intro i
      by_cases hi : i.val < r
      · simpa only [dif_pos hi] using u.property.2 ⟨i.val,hi⟩
      · simpa only [dif_neg hi] using v.property.2 ⟨r-1,by omega⟩

theorem joinedWord_left {I : Finset ℕ} {r : ℕ} (hr : 0 < r)
    {u v : IncreasingWord I r} (h : Overlap u v) (i : Fin r) :
    (joinedWord hr h).val i.castSucc = u.val i := by
  simp [joinedWord,i.isLt]

theorem joinedWord_right {I : Finset ℕ} {r : ℕ} (hr : 0 < r)
    {u v : IncreasingWord I r} (h : Overlap u v) (i : Fin r) :
    (joinedWord hr h).val i.succ = v.val i := by
  by_cases hi : i.val+1 < r
  · have he := h.1 i ⟨i.val+1,hi⟩ rfl
    simpa [joinedWord,hi] using he
  · have he : (⟨r-1,by omega⟩ : Fin r) = i := Fin.ext (by
      change r-1 = i.val
      have := i.isLt
      omega)
    simp [joinedWord,hi,he]

/-- Extend the ranks of one finite word by consecutive integers on both sides. -/
def extendWordRanks (I : Finset ℕ) {r : ℕ} (w : IncreasingWord I (r+1)) (t : ℤ) : ℤ :=
  if t < 0 then (alphabetRank I (w.val 0) : ℤ) + t
  else if ht : t < (r:ℤ)+1 then
    (alphabetRank I (w.val ⟨t.toNat,by omega⟩) : ℤ)
  else (alphabetRank I (w.val (Fin.last r)) : ℤ) + (t-r)

theorem extendWordRanks_val (I : Finset ℕ) {r : ℕ} (w : IncreasingWord I (r+1))
    (q : Fin (r+1)) :
    extendWordRanks I w q.val = alphabetRank I (w.val q) := by
  have hlt : (q.val:ℤ) < (r:ℤ)+1 := by have := q.isLt; omega
  simp [extendWordRanks,hlt]

theorem extendWordRanks_strictMono (I : Finset ℕ) {r : ℕ} (w : IncreasingWord I (r+1)) :
    StrictMono (extendWordRanks I w) := by
  let q (t : Fin (r+1)) := alphabetRank I (w.val t)
  have hq : StrictMono q := fun _ _ h =>
    alphabetRank_strictMonoOn I (w.property.2 _) (w.property.2 _) (w.property.1 h)
  intro i j hij
  change (if i<0 then (q 0:ℤ)+i else if hi : i<(r:ℤ)+1 then
      (q ⟨i.toNat,by omega⟩:ℤ) else (q (Fin.last r):ℤ)+(i-r)) <
    (if j<0 then (q 0:ℤ)+j else if hj : j<(r:ℤ)+1 then
      (q ⟨j.toNat,by omega⟩:ℤ) else (q (Fin.last r):ℤ)+(j-r))
  split_ifs with h₁ h₂ h₃ h₄ h₅
  all_goals try omega
  · have hh := hq.monotone (Fin.zero_le ⟨j.toNat,by omega⟩)
    omega
  · have hh := hq.monotone (Fin.zero_le (Fin.last r))
    omega
  · have hh := hq (show (⟨i.toNat,by omega⟩ : Fin (r+1)) < ⟨j.toNat,by omega⟩ from by
      change i.toNat < j.toNat
      omega)
    omega
  · have hh := hq.monotone (Fin.le_last ⟨i.toNat,by omega⟩)
    omega

theorem walk_padded_overlap_to_slide {I : Finset ℕ} {r N : ℕ} (hr : 0 < r)
    {u v : IncreasingWord I r} (h : Overlap u v)
    (hu : ∀ i, paddedLetter I (slideLength N) (u.val i))
    (hv : ∀ i, paddedLetter I (slideLength N) (v.val i)) :
    Walk Overlap (slideSigns 0 N) u v := by
  let w := joinedWord hr h
  have hw (i : Fin (r+1)) : paddedLetter I (slideLength N) (w.val i) := by
    dsimp [w,joinedWord]
    split
    · exact hu _
    · exact hv _
  let F := extendWordRanks I w
  let hF := extendWordRanks_strictMono I w
  let s := slideSigns 0 N
  have hBound (m : ℕ) : RankWindowBounds I r F (0+total (s.take m)) := by
    intro i
    let p := total (s.take m)
    have hp0 : 0 ≤ p := (prefix_slideSigns (Nat.zero_le N) m).1
    have hpL : p ≤ (slideLength N:ℤ) := by
      have hAbs := total_take_abs_le_length s m
      dsimp [p,slideLength,s] at *
      omega
    let t := p + (i.val:ℤ)
    have ht : 0 ≤ t := by dsimp [t]; omega
    have hi := i.isLt
    simp only [zero_add]
    change 0 ≤ extendWordRanks I w t ∧ (extendWordRanks I w t).toNat < I.card
    unfold extendWordRanks
    rw [if_neg (by omega)]
    split
    · obtain ⟨_,hlo,hhi⟩ := hw (⟨t.toNat,by omega⟩ : Fin (r+1))
      simp
      omega
    · obtain ⟨_,hlo,hhi⟩ := hw (Fin.last r)
      dsimp [t]
      omega
  have hwlk := rankWindowWalk I r F hF s 0 hBound
  have hu' : rankWindow I r F hF 0 (by simpa [total] using hBound 0) = u := by
    apply Subtype.ext
    funext q
    apply alphabetRank_injectiveOn I ((rankWindow I r F hF 0
      (by simpa [total] using hBound 0)).property.2 q) (u.property.2 q)
    rw [rankWindow_rank]
    change (extendWordRanks I w (0+(q.val:ℤ))).toNat = _
    have rep := extendWordRanks_val I w q.castSucc
    rw [zero_add]
    change extendWordRanks I w q.val = _ at rep
    rw [rep,joinedWord_left hr h]
    simp
  have hv' : rankWindow I r F hF (0+total s) (by simpa using hBound s.length) = v := by
    apply Subtype.ext
    funext q
    apply alphabetRank_injectiveOn I ((rankWindow I r F hF (0+total s)
      (by simpa using hBound s.length)).property.2 q) (v.property.2 q)
    rw [rankWindow_rank]
    have rep := extendWordRanks_val I w q.succ
    change (extendWordRanks I w ((0+total s) + q.val)).toNat = _
    rw [show total s = 1 from total_slideSigns 0 N]
    rw [show (0+1:ℤ)+(q.val:ℤ) = ((q.succ.val:ℕ):ℤ) by simp; omega,rep,joinedWord_right hr h]
    simp
  rwa [hu',hv'] at hwlk

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesJoin

-- BEGIN RETAINED MODULE ComparisonProof.SlidesShellPaths
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev WholeWordProduct {k : ℕ} (I : SlideAlphabets k) :=
  ∀ (n : ℕ) (j : Fin k), IncreasingWord (I n j) (n+1)

noncomputable def assembleWords {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) : TesterSpace k :=
  slideBoxDecode hI (fun n j => ⟨fun q => (w n j).val
    ⟨q.val,by simpa only [Nat.zero_add] using q.isLt⟩,
    fun _ _ h => (w n j).property.1 h, fun _ => (w n j).property.2 _⟩)

theorem assembleWords_shell {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) (n : ℕ) (j : Fin k) :
    shellWord ((assembleWords hI w) j) n = (w n j).val := by
  funext q
  unfold assembleWords
  rw [slideBoxDecode_shell]

theorem assembleWords_mem {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) :
    assembleWords hI w ∈ slideBox I := slideBoxDecode_mem hI _



/-- An unpadded elementary slide at one component, shell by shell. -/
def shellSlide {k : ℕ} {I : SlideAlphabets k} {n : ℕ} (j : Fin k)
    (w u : ∀ i : Fin k, IncreasingWord (I n i) (n+1)) : Prop :=
  Overlap (w j) (u j) ∧ ∀ i, i ≠ j → w i = u i

def resizeWord {I : Finset ℕ} {r t : ℕ} (w : IncreasingWord I r)
    (h : r=t) : IncreasingWord I t :=
  ⟨fun i => w.val ⟨i.val,by simpa only [h] using i.isLt⟩,
    fun _ _ hlt => w.property.1 hlt, fun _ => w.property.2 _⟩

def joinShell {k : ℕ} {I : SlideAlphabets k} {n : ℕ} (j : Fin k)
    {w u : ∀ i : Fin k, IncreasingWord (I n i) (n+1)}
    (h : shellSlide j w u) (i : Fin k) : IncreasingWord (I n i) (markedWidth (some j) n i) :=
  if hi : i=j then
    by subst i; exact resizeWord (joinedWord (Nat.succ_pos n) h.1) (by simp [markedWidth])
  else resizeWord (w i) (by simp [markedWidth,Ne.symm hi])

theorem joinShell_apply {k : ℕ} {I : SlideAlphabets k} {n : ℕ} (j : Fin k)
    {w u : ∀ i : Fin k, IncreasingWord (I n i) (n+1)} (h : shellSlide j w u)
    (second : Bool) (i : Fin k) (a : Fin (n+1)) :
    (joinShell j h i).val
      ⟨a.val + (if some j = some i ∧ second = true then 1 else 0),by
        have ha := a.isLt
        unfold markedWidth
        by_cases hji : j=i <;> cases second <;> simp [hji] <;> omega⟩ =
      (if second then (u i).val a else (w i).val a) := by
  by_cases hi : i=j
  · subst i
    cases second with
    | false =>
        simpa [joinShell,resizeWord,markedWidth] using joinedWord_left (Nat.succ_pos n) h.1 a
    | true =>
        simpa [joinShell,resizeWord,markedWidth] using joinedWord_right (Nat.succ_pos n) h.1 a
  · have hEq := h.2 i hi
    cases second <;> simp [joinShell,resizeWord,markedWidth,hi,Ne.symm hi,hEq]

theorem joinShell_congr {k : ℕ} {I : SlideAlphabets k} {n : ℕ} (j : Fin k)
    {w u w' u' : ∀ i : Fin k, IncreasingWord (I n i) (n+1)}
    (h : shellSlide j w u) (h' : shellSlide j w' u') (hw : w=w') (hu : u=u') :
    joinShell j h = joinShell j h' := by
  subst w'
  subst u'
  rfl

theorem read_joinedShells {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (j : Fin k) {w u : WholeWordProduct I}
    (h : ∀ n, shellSlide j (w n) (u n)) (second : Bool) :
    readPackedTester hk (some j) second
      (streamOfPackedBox hk hI (some j) (fun n => joinShell j (h n))) =
    assembleWords hI (if second then u else w) := by
  funext i
  apply shellWords_injective
  intro n
  funext a
  rw [read_streamOfPackedBox,assembleWords_shell,joinShell_apply]
  cases second <;> rfl

def chosenHeadWords {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hRank : enoughRanksForClosedWalks b) : WholeWordProduct I :=
  fun n j => rankWindow (I n j) (n+1) id strictMono_id 0
    (headRankBounds _ _ (by have h := hRank n; rw [hI.1] ; omega))

theorem chosen_headPaths {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hRank : enoughRanksForClosedWalks b) :
    ∀ (n : {n : ℕ // n < N}) (j : Fin k),
    Walk Overlap (slideSigns 0 N) (chosenHeadWords hI hRank n.val j)
      (chosenHeadWords hI hRank n.val j) := by
  intro n j
  exact headWord_closed_walk _ n.val N n.property (by rw [hI.1]; exact hRank n.val)

/-- A trajectory moving only the chosen component, with already prescribed
words at every intermediate head shell. -/
theorem lift_paddedSlide_to_shellPath {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I) (j : Fin k)
    (headPath : ∀ (n : {n : ℕ // n<N}), ℕ → IncreasingWord (I n.val j) (n.val+1))
    (hh0 : ∀ n, headPath n 0 = head n.val j)
    (hhEnd : ∀ n, headPath n (slideLength N) = head n.val j)
    (hhStep : ∀ (n : {n : ℕ // n<N}) (a : ℕ) (ha : a < slideLength N),
      oriented Overlap (slideSigns 0 N)[a] (headPath n a) (headPath n (a+1)))
    {x y : TesterSpace k} (hx : agreeBefore N x (assembleWords hI head))
    (hN : 1 ≤ N) (hxy : paddedSlide I N j x y) :
    ∃ p : ℕ → WholeWordProduct I,
      p 0 = wordOfTester hxy.1 ∧ p (slideLength N) = wordOfTester hxy.2.1 ∧
      (∀ m (hm : m < slideLength N) n, oriented (shellSlide j) (slideSigns 0 N)[m]
        (p m n) (p (m+1) n)) ∧
      ∀ (m : ℕ) (n : {n : ℕ // n<N}) (i : Fin k),
        (p m n.val i).val =
          if i=j then fun a => (headPath n m).val a else (head n.val i).val := by
  classical
  have tail_walk (n : {n : ℕ // N ≤ n}) :=
    walk_padded_overlap_to_slide (Nat.succ_pos n.val)
      (paddedSlide_overlap_word hN hxy n.val n.property)
      (fun q => (hxy.2.2.2 n.val n.property q).1) (fun q => (hxy.2.2.2 n.val n.property q).2)
  have tail_seq (n : {n : ℕ // N ≤ n}) := walk_sequence (tail_walk n)
  choose tail ht0 htEnd htStep using tail_seq
  let stepWord (m n : ℕ) : IncreasingWord (I n j) (n+1) :=
    if hn : n<N then headPath ⟨n,hn⟩ m else tail ⟨n,Nat.le_of_not_lt hn⟩ m
  let p (m n : ℕ) : ∀ i : Fin k, IncreasingWord (I n i) (n+1) :=
    Function.update (wordOfTester hxy.1 n) j (stepWord m n)
  have headAgreeX (n : ℕ) (hn : n<N) (i : Fin k) : wordOfTester hxy.1 n i = head n i := by
    apply Subtype.ext
    exact (hx n hn i).trans (assembleWords_shell hI head n i)
  have headAgreeY (n : ℕ) (hn : n<N) (i : Fin k) : wordOfTester hxy.2.1 n i = head n i := by
    apply Subtype.ext
    exact ((hxy.2.2.1.1 n hn i).symm.trans (hx n hn i)).trans (assembleWords_shell hI head n i)
  refine ⟨p,?_,?_,?_,?_⟩
  · funext n i
    by_cases hi : i=j
    · subst i
      by_cases hn : n<N
      · simp [p,stepWord,hn,hh0,headAgreeX n hn j]
      · simp [p,stepWord,hn,ht0]
    · simp [p,Function.update_of_ne hi]
  · funext n i
    by_cases hi : i=j
    · subst i
      by_cases hn : n<N
      · simp [p,stepWord,hn,hhEnd,headAgreeY n hn j]
      · simp [p,stepWord,hn,htEnd,slideLength]
    · simp only [p,Function.update_of_ne hi]
      apply Subtype.ext
      change shellWord (x i) n = shellWord (y i) n
      rw [hxy.2.2.1.2.1 i hi]
  · intro m hm n
    have hw : oriented Overlap (slideSigns 0 N)[m] (stepWord m n) (stepWord (m+1) n) := by
      by_cases hn : n<N
      · simpa [stepWord,hn] using hhStep ⟨n,hn⟩ m hm
      · simpa [stepWord,hn] using htStep ⟨n,Nat.le_of_not_lt hn⟩ m hm
    cases hb : (slideSigns 0 N)[m] with
    | false =>
        refine ⟨?_,fun i hi => by simp [p,Function.update_of_ne hi]⟩
        simpa [oriented,p,hb] using hw
    | true =>
        refine ⟨?_,fun i hi => by simp [p,Function.update_of_ne hi]⟩
        simpa [oriented,p,hb] using hw
  · intro m n i
    by_cases hi : i=j
    · subst i
      simp [p,stepWord,n.property]
    · simp [p,hi,headAgreeX n.val n.property i]

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesShellPaths

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedAssembly
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev ShellTagProduct (k : ℕ) := ∀ n, Fin k → Fin (n+1) → Cantor

abbrev ShellPosition (k : ℕ) := Σ n : ℕ, Fin k × Fin (n+1)

def shellPositionLetter {k : ℕ} {I : SlideAlphabets k} (w : WholeWordProduct I)
    (p : ShellPosition k) : ℕ :=
  (w p.1 p.2.1).val p.2.2

theorem orderedSlideAlphabets_mem_unique {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {n l : ℕ} {j h : Fin k} {m : ℕ}
    (hm : m ∈ I n j) (hm' : m ∈ I l h) : n=l ∧ j=h := by
  have hn : n=l := by
    rcases lt_trichotomy n l with he | he | he
    · exact (lt_irrefl _ (hI.2 n l j h (Or.inl he) m hm m hm')).elim
    · exact he
    · exact (lt_irrefl _ (hI.2 l n h j (Or.inl he) m hm' m hm)).elim
  subst l
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j h with he | he | he
  · exact (lt_irrefl _ (hI.2 n n j h (Or.inr ⟨rfl,he⟩) m hm m hm')).elim
  · exact he
  · exact (lt_irrefl _ (hI.2 n n h j (Or.inr ⟨rfl,he⟩) m hm' m hm)).elim

theorem shellPositionLetter_injective {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) :
    Function.Injective (shellPositionLetter w) := by
  rintro ⟨n,j,q⟩ ⟨l,h,u⟩ he
  have he' : (w n j).val q = (w l h).val u := he
  have hm : (w n j).val q ∈ I n j := (w n j).property.2 q
  have hm' : (w n j).val q ∈ I l h := he' ▸ (w l h).property.2 u
  obtain ⟨rfl,rfl⟩ := orderedSlideAlphabets_mem_unique hI hm hm'
  obtain rfl := (w n j).property.1.injective he'
  rfl

noncomputable def extendShellTags {k : ℕ} {I : SlideAlphabets k} (w : WholeWordProduct I)
    (t : ShellTagProduct k) (δ : ℕ → Cantor) (m : ℕ) : Cantor := by
  classical
  exact if h : ∃ p, shellPositionLetter w p = m then
    t h.choose.1 h.choose.2.1 h.choose.2.2
    else δ m

theorem extendShellTags_agree {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) (t : ShellTagProduct k)
    (δ : ℕ → Cantor) (n : ℕ) (j : Fin k) (q : Fin (n+1)) :
    extendShellTags w t δ ((w n j).val q) = t n j q := by
  have h : ∃ p, shellPositionLetter w p = (w n j).val q := ⟨⟨n,j,q⟩,rfl⟩
  have he : h.choose = ⟨n,j,q⟩ := shellPositionLetter_injective hI w h.choose_spec
  simp only [extendShellTags,dif_pos h]
  exact congrArg (fun p : ShellPosition k => t p.1 p.2.1 p.2.2) he

theorem extendShellTags_eq_bits {k : ℕ} {I : SlideAlphabets k}
    (w : WholeWordProduct I) (t t' : ShellTagProduct k) (δ : ℕ → Cantor) (D : ℕ)
    (h : ∀ n j q p, p < D → t n j q p = t' n j q p) :
    ∀ m p, p < D → extendShellTags w t δ m p = extendShellTags w t' δ m p := by
  classical
  intro m p hp
  unfold extendShellTags
  by_cases hSome : ∃ q, shellPositionLetter w q = m
  · simp only [dif_pos hSome]
    exact h _ _ _ p hp
  · simp [hSome]

def appendTaggedTail {k N : ℕ} {I : SlideAlphabets k} (head : WholeWordProduct I)
    (X : TaggedCorridorTailProduct I N) : WholeWordProduct I :=
  fun n j => if hn : N ≤ n then (X j ⟨n,hn⟩).1.val else head n j

def appendTaggedTailLabels {k N : ℕ} {I : SlideAlphabets k} (head : WholeWordProduct I)
    (δ : ℕ → Cantor) (X : TaggedCorridorTailProduct I N) : ShellTagProduct k :=
  fun n j q => if hn : N ≤ n then (X j ⟨n,hn⟩).2 q else δ ((head n j).val q)

def wholeWordsAsPacked {k : ℕ} {I : SlideAlphabets k} (w : WholeWordProduct I) :
    PackedSlideBox I none :=
  fun n j => resizeWord (w n j) (by simp [markedWidth])

noncomputable def evaluateTaggedTail {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    (g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A)
    (head : WholeWordProduct I) (defaults : ℕ → Cantor) (X : TaggedCorridorTailProduct I N) :
    Quadrant D → A :=
  let w := appendTaggedTail head X
  let t := appendTaggedTailLabels head defaults X
  g (wholeWordsAsPacked w,extendShellTags w t defaults)

theorem taggedFiniteReading_of_prefix {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (head : WholeWordProduct I) (defaults : ℕ → Cantor) (Q depth : ℕ → ℕ)
    (hRead : ∀ l (w : PackedSlideBox I none) (r r' : ℕ → Cantor),
      (∀ m p, p < depth l → r m p = r' m p) →
      ∀ v : Quadrant D, (∀ h, v h ≤ Q l) → g (w,r) v = g (w,r') v) :
    TaggedFiniteReading (N := N) (evaluateTaggedTail g head defaults) Q depth := by
  intro l X Y hW hT v hv
  have hw : appendTaggedTail head X = appendTaggedTail head Y := by
    funext n j
    by_cases hn : N ≤ n <;> simp [appendTaggedTail,hn,hW]
  have ht (n : ℕ) (j : Fin k) (q : Fin (n+1)) (p : ℕ) (hp : p < depth l) :
      appendTaggedTailLabels head defaults X n j q p = appendTaggedTailLabels head defaults Y n j q p := by
    by_cases hn : N ≤ n
    · simpa [appendTaggedTailLabels,hn] using hT j ⟨n,hn⟩ q p hp
    · simp [appendTaggedTailLabels,hn]
  unfold evaluateTaggedTail
  rw [hw]
  exact hRead l _ _ _ (extendShellTags_eq_bits _ _ _ _ _ ht) v hv

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedAssembly

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedSynchronized
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem taggedPaddedOverlap_all_common {I : Finset ℕ} {r L : ℕ}
    {X Y : TaggedPaddedWord I r L} (h : taggedPaddedOverlap X Y)
    (u v : Fin r) (he : X.1.val.val u = Y.1.val.val v) :
    X.2 u = Y.2 v := by
  have hv : v.val+1 < r := by
    by_contra! hn
    have hl : v.val+1 = r := by omega
    have hx : X.1.val.val u ≤ X.1.val.val v := X.1.val.property.1.monotone (by
      change u.val ≤ v.val
      have := u.isLt
      omega)
    have hlt := h.1.2 v hl
    omega
  let v' : Fin r := ⟨v.val+1,hv⟩
  have hx : X.1.val.val v' = Y.1.val.val v := h.1.1 v v' rfl
  have hu : u = v' := X.1.val.property.1.injective (he.trans hx.symm)
  subst u
  exact h.2 v v' rfl

theorem appendTaggedTail_common_label {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I) (defaults : ℕ → Cantor)
    {X Y : TaggedCorridorTailProduct I N} {j : Fin k} (h : taggedTailAdjacent j X Y)
    (v w : ShellPosition k)
    (he : shellPositionLetter (appendTaggedTail head X) v =
      shellPositionLetter (appendTaggedTail head Y) w) :
    appendTaggedTailLabels head defaults X v.1 v.2.1 v.2.2 =
      appendTaggedTailLabels head defaults Y w.1 w.2.1 w.2.2 := by
  rcases v with ⟨n,i,u⟩
  rcases w with ⟨l,h',v⟩
  change (appendTaggedTail head X n i).val u = (appendTaggedTail head Y l h').val v at he
  have hLeft := (appendTaggedTail head X n i).property.2 u
  have hRight := (appendTaggedTail head Y l h').property.2 v
  rw [← he] at hRight
  obtain ⟨rfl,rfl⟩ := orderedSlideAlphabets_mem_unique hI hLeft hRight
  by_cases hn : N ≤ n
  · simp only [appendTaggedTailLabels,dif_pos hn]
    have hWord : (X i ⟨n,hn⟩).1.val.val u = (Y i ⟨n,hn⟩).1.val.val v :=
      by simpa only [appendTaggedTail,dif_pos hn] using he
    by_cases hj : i=j
    · subst i
      exact taggedPaddedOverlap_all_common (h.2 ⟨n,hn⟩) u v hWord
    · have hComp := congrFun (h.1 i hj) ⟨n,hn⟩
      rw [← hComp] at hWord ⊢
      rw [(X i ⟨n,hn⟩).1.val.property.1.injective hWord]
  · simp only [appendTaggedTailLabels,dif_neg hn]
    exact congrArg defaults (by simpa only [appendTaggedTail,dif_neg hn] using he)

theorem exists_synchronizedTailTags {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I) (defaults : ℕ → Cantor)
    {X Y : TaggedCorridorTailProduct I N} {j : Fin k} (h : taggedTailAdjacent j X Y) :
    ∃ r : ℕ → Cantor,
      (∀ n j q, r ((appendTaggedTail head X n j).val q) = appendTaggedTailLabels head defaults X n j q) ∧
      (∀ n j q, r ((appendTaggedTail head Y n j).val q) = appendTaggedTailLabels head defaults Y n j q) := by
  classical
  let wX := appendTaggedTail head X
  let wY := appendTaggedTail head Y
  let tX := appendTaggedTailLabels head defaults X
  let tY := appendTaggedTailLabels head defaults Y
  let r := extendShellTags wX tX (extendShellTags wY tY defaults)
  refine ⟨r,extendShellTags_agree hI _ _ _,fun n i q => ?_⟩
  let m := (wY n i).val q
  change r m = tY n i q
  by_cases he : ∃ p, shellPositionLetter wX p = m
  · have h := appendTaggedTail_common_label hI head defaults h he.choose ⟨n,i,q⟩ he.choose_spec
    simpa only [r,extendShellTags,dif_pos he] using h
  · have hRest : r m = extendShellTags wY tY defaults m := by
      unfold r
      simp only [extendShellTags,dif_neg he]
    exact hRest.trans (extendShellTags_agree hI wY tY defaults n i q)

def EvalTagsExtensional {k D : ℕ} {I : SlideAlphabets k} {A : Type*}
    (g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A) : Prop :=
  ∀ (w : WholeWordProduct I) (r r' : ℕ → Cantor),
    (∀ n j q, r ((w n j).val q) = r' ((w n j).val q)) →
    g (wholeWordsAsPacked w,r) = g (wholeWordsAsPacked w,r')

theorem evaluateTaggedTail_from_tags {k D N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ} {A : Type*}
    (hI : orderedSlideAlphabets I b)
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (hG : EvalTagsExtensional g) (head : WholeWordProduct I) (defaults : ℕ → Cantor)
    (X : TaggedCorridorTailProduct I N) (r : ℕ → Cantor)
    (hr : ∀ n j q, r ((appendTaggedTail head X n j).val q) = appendTaggedTailLabels head defaults X n j q) :
    evaluateTaggedTail g head defaults X = g (wholeWordsAsPacked (appendTaggedTail head X),r) := by
  apply hG
  intro n j q
  change extendShellTags _ _ _ _ = _
  rw [extendShellTags_agree hI]
  exact (hr n j q).symm

theorem assembleTaggedTail_eq {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I)
    (X : TaggedCorridorTailProduct I N) :
    assembleWords hI (appendTaggedTail head X) =
      corridorTester hI (assembleWords_mem hI head) (fun j n => (X j n).1) := by
  funext j
  apply shellWords_injective
  intro n
  rw [assembleWords_shell]
  by_cases hn : N ≤ n
  · rw [corridorTester_tail_word _ _ _ _ _ hn]
    simp [appendTaggedTail,hn]
  · rw [corridorTester_head_word _ _ _ n (Nat.lt_of_not_ge hn) j,assembleWords_shell]
    simp [appendTaggedTail,hn]

theorem taggedAdjacent_paddedSlide {k N : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (head : WholeWordProduct I)
    {X Y : TaggedCorridorTailProduct I N} {j : Fin k} (h : taggedTailAdjacent j X Y) :
    paddedSlide I N j (assembleWords hI (appendTaggedTail head X))
      (assembleWords hI (appendTaggedTail head Y)) := by
  rw [assembleTaggedTail_eq,assembleTaggedTail_eq]
  exact corridorTester_paddedSlide hI (assembleWords_mem hI head) j
    (fun i hi => funext fun n => congrArg Prod.fst (congrFun (h.1 i hi) n))
    (fun n => (h.2 n).1)

theorem wordOfTester_assemble {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I)
    (hm : assembleWords hI w ∈ slideBox I) :
    wordOfTester hm = w := by
  funext n i
  apply Subtype.ext
  exact assembleWords_shell hI w n i

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedSynchronized

-- BEGIN RETAINED MODULE ComparisonProof.SlidesStabilize
section


set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev SignedShellPath {k N : ℕ} {I : SlideAlphabets k} (j : Fin k)
    (p : ℕ → WholeWordProduct I) :=
  ∀ (m : ℕ) (hm : m < slideLength N) (n : ℕ),
    oriented (shellSlide j) (slideSigns 0 N)[m] (p m n) (p (m+1) n)

def directedShellStep {k N : ℕ} {I : SlideAlphabets k} {j : Fin k}
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) (hm : m < slideLength N) :
    PackedSlideBox I (some j) :=
  fun n => joinShell j (w := (if (slideSigns 0 N)[m] then p m else p (m+1)) n)
    (u := (if (slideSigns 0 N)[m] then p (m+1) else p m) n) (by
      have he := h m hm n
      cases hx : (slideSigns 0 N)[m] <;> simpa [oriented,hx] using he)









theorem forward_forward_concat {U A : Type*} [AddCommMonoid U]
    (a b : U) (x : U → A) : forward a (forward b x) = forward (a+b) x := by
  funext v
  unfold forward
  rw [add_assoc]

theorem forward_pair_concat {U A : Type*} [AddCommMonoid U]
    {x y z : U → A} {a a' b b' : U}
    (ha : forward a x = forward a' y) (hb : forward b y = forward b' z) :
    forward (a+b) x = forward (a'+b') z := by
  calc
    forward (a+b) x = forward b (forward a x) := by rw [forward_forward_concat, add_comm]
    _ = forward b (forward a' y) := congrArg (forward b) ha
    _ = forward a' (forward b y) := by simp [forward_forward_concat, add_comm]
    _ = forward a' (forward b' z) := congrArg (forward a') hb
    _ = forward (a'+b') z := forward_forward_concat _ _ _







end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesStabilize

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedStabilize
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

structure TaggedElementaryReading {k D : ℕ} {A : Type*} {I : SlideAlphabets k}
    (N : ℕ) (g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A) where
  crops : (j : Fin k) → PackedSlideBox I (some j) → Quadrant D × Quadrant D
  cropsBound : ∀ j (w : PackedSlideBox I (some j)) i, (crops j w).1 i ≤ N ∧ (crops j w).2 i ≤ N
  cropsUniform : ∀ j (w u : PackedSlideBox I (some j)), (∀ n < N, w n = u n) → crops j w = crops j u
  cropsWitness : ∀ j (w u : WholeWordProduct I) (r : ℕ → Cantor)
      (h : ∀ n, shellSlide j (w n) (u n)),
    let a := crops j (fun n => joinShell j (h n))
    forward a.1 (g (wholeWordsAsPacked w,r)) = forward a.2 (g (wholeWordsAsPacked u,r))

def taggedStepCrops {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) : Quadrant D × Quadrant D :=
  if hm : m < slideLength N then
    let crops := reading.crops j (directedShellStep p h m hm)
    if (slideSigns 0 N)[m] then crops else crops.swap
  else (0,0)

theorem taggedStepCrops_spec {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) (hm : m < slideLength N) (r : ℕ → Cantor) :
    forward (taggedStepCrops reading j p h m).1 (g (wholeWordsAsPacked (p m),r)) =
      forward (taggedStepCrops reading j p h m).2 (g (wholeWordsAsPacked (p (m+1)),r)) := by
  let w := if (slideSigns 0 N)[m] then p m else p (m+1)
  let u := if (slideSigns 0 N)[m] then p (m+1) else p m
  have hu (n : ℕ) : shellSlide j (w n) (u n) := by
    dsimp [w,u]
    have ho := h m hm n
    cases hs : (slideSigns 0 N)[m] <;> simpa [oriented,hs] using ho
  have hw := reading.cropsWitness j w u r hu
  change forward (reading.crops j (directedShellStep p h m hm)).1 (g (wholeWordsAsPacked w,r)) =
    forward (reading.crops j (directedShellStep p h m hm)).2 (g (wholeWordsAsPacked u,r)) at hw
  unfold taggedStepCrops
  simp only [dif_pos hm]
  cases hs : (slideSigns 0 N)[m]
  · simpa [hs,w,u] using hw.symm
  · simpa [hs,w,u] using hw

theorem taggedStepCrops_bound {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) (i : Fin D) :
    (taggedStepCrops reading j p h m).1 i ≤ N ∧ (taggedStepCrops reading j p h m).2 i ≤ N := by
  by_cases hm : m < slideLength N
  · have hBound := reading.cropsBound j (directedShellStep p h m hm) i
    cases hs : (slideSigns 0 N)[m]
    · simpa [taggedStepCrops,hm,hs] using hBound.symm
    · simpa [taggedStepCrops,hm,hs] using hBound
  · simp [taggedStepCrops,hm]

theorem taggedStepCrops_unchanged {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    {p q : ℕ → WholeWordProduct I} (hp : SignedShellPath (N := N) j p)
    (hq : SignedShellPath (N := N) j q)
    (he : ∀ m n, n < N → p m n = q m n) (m : ℕ) :
    taggedStepCrops reading j p hp m = taggedStepCrops reading j q hq m := by
  unfold taggedStepCrops
  by_cases hm : m < slideLength N
  · simp only [dif_pos hm]
    have hSame := reading.cropsUniform j (directedShellStep p hp m hm)
      (directedShellStep q hq m hm) (fun n hn => by
        unfold directedShellStep
        apply joinShell_congr j
        · cases hs : (slideSigns 0 N)[m] <;> simp [he _ _ hn]
        · cases hs : (slideSigns 0 N)[m] <;> simp [he _ _ hn])
    rw [hSame]
  · simp [hm]

theorem compose_taggedStepCrops {k D N : ℕ} {A : Type*} {I : SlideAlphabets k}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (reading : TaggedElementaryReading N g) (j : Fin k)
    (p : ℕ → WholeWordProduct I) (h : SignedShellPath (N := N) j p)
    (m : ℕ) (hm : m ≤ slideLength N) (r : ℕ → Cantor) :
    forward (∑ i ∈ Finset.range m,(taggedStepCrops reading j p h i).1) (g (wholeWordsAsPacked (p 0),r)) =
      forward (∑ i ∈ Finset.range m,(taggedStepCrops reading j p h i).2) (g (wholeWordsAsPacked (p m),r)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact forward_pair_concat (ih (Nat.le_of_succ_le hm))
      (taggedStepCrops_spec reading j p h m (Nat.lt_of_succ_le hm) r)

theorem taggedSlide_uniform_crops {k D N : ℕ} {A : Type*} {I : SlideAlphabets k} {b : ℕ → ℕ}
    {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (hI : orderedSlideAlphabets I b) (hRank : enoughRanksForClosedWalks b)
    (hN : 1 ≤ N) (reading : TaggedElementaryReading N g) (hG : EvalTagsExtensional g)
    (defaults : ℕ → Cantor) :
    ∃ a a' : Fin k → Quadrant D,
      TaggedCropWitnesses (evaluateTaggedTail (N := N) g (chosenHeadWords hI hRank) defaults) a a' := by
  classical
  let head := chosenHeadWords hI hRank
  suffices hEach : ∀ j : Fin k, ∃ a b : Quadrant D,
      (∀ i, a i ≤ cropBound N ∧ b i ≤ cropBound N) ∧
      (∀ (X Y : TaggedCorridorTailProduct I N), taggedTailAdjacent j X Y →
        forward a (evaluateTaggedTail g head defaults X) =
        forward b (evaluateTaggedTail g head defaults Y)) by
    choose a b hBound hWitness using hEach
    exact ⟨a,b,hBound,hWitness⟩
  intro j
  choose headPath hStart hEnd hStep using fun n : {n : ℕ // n < N} =>
    walk_sequence (chosen_headPaths hI hRank n j)
  have paths {X Y : TaggedCorridorTailProduct I N} (hAdj : taggedTailAdjacent j X Y) :
      ∃ p : ℕ → WholeWordProduct I,
        p 0 = appendTaggedTail head X ∧ p (slideLength N) = appendTaggedTail head Y ∧
        SignedShellPath (N := N) j p ∧
        ∀ (m : ℕ) (n : {n : ℕ // n<N}) (i : Fin k),
          (p m n.val i).val =
            if i=j then (headPath n m).val else (head n.val i).val := by
    have hPair := taggedAdjacent_paddedSlide hI head hAdj
    have hx : agreeBefore N (assembleWords hI (appendTaggedTail head X)) (assembleWords hI head) := by
      intro n hn i
      rw [assembleWords_shell,assembleWords_shell]
      simp [appendTaggedTail,Nat.not_le_of_lt hn]
    obtain ⟨p,hp₀,hp₁,hps,hph⟩ :=
      lift_paddedSlide_to_shellPath hI head j headPath hStart hEnd hStep hx hN hPair
    exact ⟨p,hp₀.trans (wordOfTester_assemble hI _ _),hp₁.trans (wordOfTester_assemble hI _ _),hps,hph⟩
  by_cases hEx : ∃ X Y : TaggedCorridorTailProduct I N, taggedTailAdjacent j X Y
  · obtain ⟨X₀,Y₀,hAdj₀⟩ := hEx
    obtain ⟨p₀,_hp₀,_hp₁,hps₀,hph₀⟩ := paths hAdj₀
    let S := Finset.range (slideLength N)
    let a := ∑ m ∈ S,(taggedStepCrops reading j p₀ hps₀ m).1
    let a' := ∑ m ∈ S,(taggedStepCrops reading j p₀ hps₀ m).2
    refine ⟨a,a',fun i => ?_,fun X Y hAdj => ?_⟩
    · have hcap : slideLength N * N ≤ cropBound N := by
        unfold cropBound
        rw [Nat.mul_comm (slideLength N)]
        exact Nat.mul_le_mul_right _ (by omega)
      constructor
      · apply le_trans _ hcap
        simp only [a,Finset.sum_apply]
        calc
          _ ≤ ∑ _ ∈ S, N := Finset.sum_le_sum fun m _ => (taggedStepCrops_bound reading j p₀ hps₀ m i).1
          _ = _ := by simp [S,Nat.mul_comm]
      · apply le_trans _ hcap
        simp only [a',Finset.sum_apply]
        calc
          _ ≤ ∑ _ ∈ S, N := Finset.sum_le_sum fun m _ => (taggedStepCrops_bound reading j p₀ hps₀ m i).2
          _ = _ := by simp [S,Nat.mul_comm]
    · obtain ⟨p,hp₀,hp₁,hps,hph⟩ := paths hAdj
      have hHead (m n : ℕ) (hn : n<N) : p m n = p₀ m n := by
        funext i
        apply Subtype.ext
        exact (hph m ⟨n,hn⟩ i).trans (hph₀ m ⟨n,hn⟩ i).symm
      have hCrop (m : ℕ) := taggedStepCrops_unchanged reading j hps hps₀ hHead m
      obtain ⟨r,hX,hY⟩ := exists_synchronizedTailTags hI head defaults hAdj
      have he := compose_taggedStepCrops reading j p hps _ le_rfl r
      simp only [hCrop,hp₀,hp₁] at he
      rwa [evaluateTaggedTail_from_tags hI hG head defaults X r hX,
        evaluateTaggedTail_from_tags hI hG head defaults Y r hY]
  · exact ⟨0,0,fun _ => by simp,fun X Y hAdj => (hEx ⟨X,Y,hAdj⟩).elim⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedStabilize

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedCopy
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def padTagPrefix (d : ℕ) (base tag : Cantor) : Cantor :=
  fun p => if p<d then base p else tag (p-d)

theorem padTagPrefix_continuous (d : ℕ) (base : Cantor) :
    Continuous (padTagPrefix d base) := by
  apply continuous_pi
  intro p
  by_cases hp : p<d
  · simpa [padTagPrefix,hp] using (continuous_const : Continuous (fun _ : Cantor => base p))
  · simpa [padTagPrefix,hp] using (continuous_apply (p-d) : Continuous (fun x : Cantor => x (p-d)))

theorem padTagPrefix_injective (d : ℕ) (base : Cantor) :
    Function.Injective (padTagPrefix d base) := by
  intro x y h
  funext p
  have he := congrFun h (d+p)
  simpa [padTagPrefix,show ¬ d+p<d by omega] using he

def middleLetter {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j : Fin k) (n : {n : ℕ // N ≤ n}) : ℕ :=
  (corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) false false).val.val
    ⟨n.val/2,by omega⟩

theorem middleLetter_mem {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j : Fin k) (n : {n : ℕ // N ≤ n}) : middleLetter hI hBounds j n ∈ I n.val j :=
  (corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) false false).val.property.2 _

theorem middleLetter_rank {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j : Fin k) (n : {n : ℕ // N ≤ n}) :
    alphabetRank (I n.val j) (middleLetter hI hBounds j n) = b n.val+4*(n.val/2) := by
  rw [middleLetter,corridorStartWord_rank]
  change ((b n.val : ℤ) + 4 * ((n.val/2 : ℕ):ℤ)).toNat = b n.val+4*(n.val/2)
  omega

theorem middleLetter_injective {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k) :
    Function.Injective (middleLetter (N := N) hI hBounds j) := by
  intro n n' he
  apply Subtype.ext
  exact (orderedSlideAlphabets_mem_unique hI (middleLetter_mem hI hBounds j n)
    (he ▸ middleLetter_mem hI hBounds j n')).1

noncomputable def middleRawTags {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults : ℕ → Cantor) (r : ℕ → Cantor) (m : ℕ) : Cantor := by
  classical
  exact if h : ∃ n : {n : ℕ // N ≤ n}, middleLetter hI hBounds j n = m then
      padTagPrefix (depth h.choose.val) (defaults m) (r (h.choose.val-N))
    else defaults m

theorem middleRawTags_at {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults r : ℕ → Cantor) (n : {n : ℕ // N ≤ n}) :
    middleRawTags (N := N) hI hBounds j depth defaults r (middleLetter hI hBounds j n) =
      padTagPrefix (depth n.val) (defaults (middleLetter hI hBounds j n)) (r (n.val-N)) := by
  have h : ∃ n' : {n : ℕ // N ≤ n}, middleLetter hI hBounds j n'=middleLetter hI hBounds j n := ⟨n,rfl⟩
  have he : h.choose = n := middleLetter_injective hI hBounds j h.choose_spec
  simp only [middleRawTags,dif_pos h,he]

theorem middleRawTags_continuous {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults : ℕ → Cantor) :
    Continuous (middleRawTags (N := N) hI hBounds j depth defaults) := by
  apply continuous_pi
  intro m
  classical
  by_cases h : ∃ n : {n : ℕ // N ≤ n}, middleLetter hI hBounds j n = m
  · simpa only [middleRawTags,dif_pos h] using
      (padTagPrefix_continuous (depth h.choose.val) (defaults m)).comp (continuous_apply (h.choose.val-N))
  · simpa only [middleRawTags,dif_neg h] using (continuous_const : Continuous (fun _ : ℕ → Cantor => defaults m))

theorem middleRawTags_at_other {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults r : ℕ → Cantor)
    (n : ℕ) (i : Fin k) {m : ℕ} (hm : m∈I n i)
    (hOther : n<N ∨ i≠j ∨ alphabetRank (I n i) m ≠ b n+4*(n/2)) :
    middleRawTags (N := N) hI hBounds j depth defaults r m = defaults m := by
  classical
  have hn : ¬ ∃ t : {n : ℕ // N ≤ n}, middleLetter hI hBounds j t = m := by
    rintro ⟨t,rfl⟩
    obtain ⟨ht,hi⟩ := orderedSlideAlphabets_mem_unique hI hm (middleLetter_mem hI hBounds j t)
    subst n i
    have := t.property
    rcases hOther with hh | hh | hh
    · omega
    · exact hh rfl
    · exact hh (middleLetter_rank hI hBounds j t)
  simp only [middleRawTags,dif_neg hn]

theorem middleRawTags_agree {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults r : ℕ → Cantor) :
    TailTagsAgree (N := N) I b depth j (middleRawTags (N := N) hI hBounds j depth defaults r) defaults := by
  refine ⟨fun n _ i m hm h => middleRawTags_at_other hI hBounds j depth defaults r n i hm (Or.inr h),?_⟩
  intro n hn i m hm p hp
  classical
  by_cases he : ∃ t : {n : ℕ // N ≤ n}, middleLetter hI hBounds j t = m
  · obtain ⟨t,rfl⟩ := he
    obtain ⟨ht,hi⟩ := orderedSlideAlphabets_mem_unique hI hm (middleLetter_mem hI hBounds j t)
    subst n i
    rw [middleRawTags_at,padTagPrefix,if_pos hp]
  · simp only [middleRawTags,dif_neg he]

theorem middleRawTags_late {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (j : Fin k)
    (depth : ℕ → ℕ) (defaults r s : ℕ → Cantor)
    {n L : ℕ} (hL : N+L ≤ n) (hr : ∀ l ≥ L, r l = s l)
    (i : Fin k) {m : ℕ} (hm : m∈I n i) :
    middleRawTags (N := N) hI hBounds j depth defaults r m =
      middleRawTags (N := N) hI hBounds j depth defaults s m := by
  classical
  by_cases he : ∃ t : {n : ℕ // N ≤ n}, middleLetter hI hBounds j t = m
  · obtain ⟨t,rfl⟩ := he
    obtain ⟨ht,hi⟩ := orderedSlideAlphabets_mem_unique hI hm (middleLetter_mem hI hBounds j t)
    subst n i
    rw [middleRawTags_at,middleRawTags_at,hr _ (by omega)]
  · simp only [middleRawTags,dif_neg he]

def taggedReferenceWords {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) : WholeWordProduct I :=
  appendTaggedTail head (taggedReferenceTail (N := N) hI hBounds (fun _ _ => false))

theorem taggedReferenceWords_eq {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (r : ℕ → Cantor) :
    appendTaggedTail head (taggedReferenceTail (N := N) hI hBounds r) =
      taggedReferenceWords (N := N) hI hBounds head := by
  funext n j
  by_cases hn : N ≤ n <;> simp [appendTaggedTail,taggedReferenceWords,taggedReferenceTail,tagPaddedWord,hn]

theorem taggedReference_observes_middle {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (j : Fin k) (n : {n : ℕ // N ≤ n})
    (v : Quadrant (k+1)) (hCoord : slideCoordinate j v = (n.val-n.val/2,n.val/2)) :
    (slideName (assembleWords hI (taggedReferenceWords (N := N) hI hBounds head)) v).2 j =
      middleLetter hI hBounds j n := by
  change planarLabel ((assembleWords hI (taggedReferenceWords (N := N) hI hBounds head)) j)
    (slideCoordinate j v) = _
  rw [hCoord]
  change shellWord _ n.val (⟨n.val/2,by omega⟩ : Fin (n.val+1)) = _
  rw [assembleWords_shell]
  simp [taggedReferenceWords,appendTaggedTail,n.property,taggedReferenceTail,tagPaddedWord,middleLetter]

theorem slideName_letter_mem {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (h : x ∈ slideBox I) (a : Quadrant (k+1)) (j : Fin k) :
    (slideName x a).2 j ∈ I (slideGrade a) j :=
  h _ j ⟨a j.succ,Nat.lt_succ_of_le (le_slideGrade a j.succ)⟩

noncomputable def middleTagCopy {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (j : Fin k) (depth : ℕ → ℕ) (defaults : ℕ → Cantor)
    (combine : (Fin k → Cantor) → Cantor) (tag : ℕ → Cantor → Cantor)
    (r : ℕ → Cantor) : Quadrant (k+1) → Cantor :=
  taggedTesterEncoding combine
    (assembleWords hI (taggedReferenceWords (N := N) hI hBounds head),
      fun m => tag m (middleRawTags (N := N) hI hBounds j depth defaults r m))

theorem middleTagCopy_isEmbedding {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (j : Fin k) (depth : ℕ → ℕ) (defaults : ℕ → Cantor)
    (combine : (Fin k → Cantor) → Cantor) (hc : Continuous combine) (hci : Function.Injective combine)
    (tag : ℕ → Cantor → Cantor) (hTag : ∀ m, Topology.IsEmbedding (tag m)) :
    Topology.IsEmbedding (middleTagCopy (N := N) hI hBounds head j depth defaults combine tag) := by
  apply Topology.IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · exact (taggedTesterEncoding_continuous hc).comp <| continuous_const.prodMk <|
      continuous_pi fun m => (hTag m).continuous.comp <|
        (continuous_apply m).comp (middleRawTags_continuous (N := N) hI hBounds j depth defaults)
  · intro r s he
    funext t
    let n : {n : ℕ // N ≤ n} := ⟨N+t,by omega⟩
    obtain ⟨v,hv⟩ := slideCoordinate_surjective j (n.val-n.val/2,n.val/2)
    have hm := taggedReference_observes_middle hI hBounds head j n v hv
    have hEval := tagLetter_injective (congrFun he v)
    have hTogether := congrFun (hci (congrArg Prod.snd hEval)) j
    change tag _ (middleRawTags (N := N) hI hBounds j depth defaults r _) =
      tag _ (middleRawTags (N := N) hI hBounds j depth defaults s _) at hTogether
    rw [hm] at hTogether
    have hRaw := (hTag _).injective hTogether
    rw [middleRawTags_at,middleRawTags_at] at hRaw
    have hh := padTagPrefix_injective _ _ hRaw
    simpa [n] using hh

theorem middleTagCopy_reduces {k N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (head : WholeWordProduct I) (j : Fin k) (depth : ℕ → ℕ) (defaults : ℕ → Cantor)
    (combine : (Fin k → Cantor) → Cantor) (hc : Function.Injective combine)
    (tag : ℕ → Cantor → Cantor) (hTag : ∀ m, Function.Injective (tag m)) (r s : ℕ → Cantor) :
    E1 r s ↔ ShiftRel (k+1) Cantor
      (middleTagCopy (N := N) hI hBounds head j depth defaults combine tag r)
      (middleTagCopy (N := N) hI hBounds head j depth defaults combine tag s) := by
  let w := taggedReferenceWords (N := N) hI hBounds head
  let x := assembleWords hI w
  let R (z : ℕ → Cantor) (m : ℕ) := tag m (middleRawTags (N := N) hI hBounds j depth defaults z m)
  change E1 r s ↔ ShiftRel (k+1) Cantor (taggedTesterEncoding combine (x,R r))
    (taggedTesterEncoding combine (x,R s))
  rw [← taggedTesterEncoding_iff hc]
  constructor
  · rintro ⟨L,hL⟩
    let a : Quadrant (k+1) := Fin.cons (N+L) (fun _ : Fin k => 0)
    have ha : slideGrade a = N+L := by simp [slideGrade,a,Fin.sum_univ_succ]
    refine ⟨a,a,rfl,rfl,fun v => ?_⟩
    funext i
    let m := (slideName x (v+a)).2 i
    have hm := slideName_letter_mem (assembleWords_mem hI w) (v+a) i
    have hg : N+L ≤ slideGrade (v+a) := by rw [slideGrade_add,ha]; omega
    exact congrArg (tag m) (middleRawTags_late hI hBounds j depth defaults r s hg hL i hm)
  · rintro ⟨a,a',_hGrade,hSh,hTags⟩
    refine ⟨2 * slideGrade a,fun t ht => ?_⟩
    let n : {n : ℕ // N ≤ n} := ⟨N+t,by omega⟩
    let q := n.val/2
    let p := (n.val-q,q)
    let e := slideCoordinate j a
    have he₁ : e.1 ≤ p.1 := by
      have hj := le_slideGrade a j.succ
      dsimp [e,slideCoordinate,p,q,n]
      omega
    have he₂ : e.2 ≤ p.2 := by
      have hj := le_slideGrade a j.succ
      dsimp [e,slideCoordinate,p,q,n]
      omega
    obtain ⟨v,hv⟩ := slideCoordinate_surjective j (p.1-e.1,p.2-e.2)
    have hv' : slideCoordinate j (v+a) = p := by
      rw [slideCoordinate_add,hv]
      exact Prod.ext (Nat.sub_add_cancel he₁) (Nat.sub_add_cancel he₂)
    have hm := taggedReference_observes_middle hI hBounds head j n (v+a) hv'
    have hName : (slideName x (v+a)).2 = (slideName x (v+a')).2 := by
      rw [slideName_observation_add,slideName_observation_add,hSh]
    have htj := congrFun (hTags v) j
    change R r ((slideName x (v+a)).2 j) = R s ((slideName x (v+a')).2 j) at htj
    rw [← congrFun hName j] at htj
    change (slideName x (v+a)).2 j = middleLetter hI hBounds j n at hm
    rw [hm] at htj
    have hRaw := hTag _ htj
    rw [middleRawTags_at,middleRawTags_at] at hRaw
    have hh := padTagPrefix_injective _ _ hRaw
    simpa [n] using hh

theorem evaluateTaggedReference_of_middleTags {k D N : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    {A : Type*} {g : (PackedSlideBox I none × (ℕ → Cantor)) → Quadrant D → A}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (hG : EvalTagsExtensional g) (head : WholeWordProduct I)
    (j : Fin k) (depth : ℕ → ℕ) (defaults r : ℕ → Cantor) :
    evaluateTaggedTail (N := N) g head defaults
      (taggedReferenceTail hI hBounds (middleRawTags (N := N) hI hBounds j depth defaults r)) =
      g (wholeWordsAsPacked (taggedReferenceWords (N := N) hI hBounds head),
        middleRawTags (N := N) hI hBounds j depth defaults r) := by
  let u := middleRawTags (N := N) hI hBounds j depth defaults r
  let X := taggedReferenceTail (N := N) hI hBounds u
  rw [← taggedReferenceWords_eq hI hBounds head u]
  apply evaluateTaggedTail_from_tags hI hG head defaults X u
  intro n i q
  by_cases hn : N ≤ n
  · simp [appendTaggedTail,appendTaggedTailLabels,hn,taggedReferenceTail,X,tagPaddedWord]
  · simpa [appendTaggedTail,appendTaggedTailLabels,hn] using
      (middleRawTags_at_other hI hBounds j depth defaults r n i ((head n i).property.2 q)
        (Or.inl (Nat.lt_of_not_ge hn)))

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedCopy

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTaggedEndpoint
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem read_plain_packedWords_assemble {k : ℕ} (hk : 0 < k)
    {I : SlideAlphabets k} {b : ℕ → ℕ} (hI : orderedSlideAlphabets I b)
    (w : WholeWordProduct I) (side : Bool) :
    readPackedTester hk none side (streamOfPackedBox hk hI none (wholeWordsAsPacked w)) =
      assembleWords hI w := by
  funext j
  apply shellWords_injective
  intro n
  funext q
  rw [read_streamOfPackedBox,assembleWords_shell]
  simp [wholeWordsAsPacked,resizeWord]

noncomputable def packedTaggedOutput {k D : ℕ} (hk : 0 < k)
    {I : SlideAlphabets k} {b : ℕ → ℕ} (hI : orderedSlideAlphabets I b)
    {A : Type*} (f : (Quadrant (k+1) → Cantor) → (Quadrant D → A))
    (combine : (Fin k → Cantor) → Cantor) (tag : ℕ → Cantor → Cantor)
    (z : PackedSlideBox I none × (ℕ → Cantor)) : Quadrant D → A :=
  f (taggedTesterEncoding combine
    (readPackedTester hk none false (streamOfPackedBox hk hI none z.1),fun m => tag m (z.2 m)))

theorem packedTaggedOutput_extensional {k D : ℕ} (hk : 0 < k)
    {I : SlideAlphabets k} {b : ℕ → ℕ} (hI : orderedSlideAlphabets I b)
    {A : Type*} (f : (Quadrant (k+1) → Cantor) → (Quadrant D → A))
    (combine : (Fin k → Cantor) → Cantor) (tag : ℕ → Cantor → Cantor) :
    EvalTagsExtensional (packedTaggedOutput hk hI f combine tag) := by
  intro w r s h
  dsimp only [packedTaggedOutput]
  apply congrArg f
  rw [read_plain_packedWords_assemble hk hI]
  funext v
  have ht : taggedName (assembleWords hI w,fun m => tag m (r m)) v =
      taggedName (assembleWords hI w,fun m => tag m (s m)) v := by
    funext j
    let n := slideGrade v
    let q : Fin (n+1) := ⟨v j.succ,Nat.lt_succ_of_le (le_slideGrade v j.succ)⟩
    have hw : (slideName (assembleWords hI w) v).2 j = (w n j).val q :=
      congrFun (assembleWords_shell hI w n j) q
    unfold taggedName
    dsimp only
    rw [hw,h n j q]
  simp only [taggedTesterEncoding,ht]

theorem cantorToCountableCollapse_of_boxReading {k N : ℕ} (hk : 0 < k) (hN : 1 ≤ N)
    {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (hRanks : enoughRanksForClosedWalks b) (hChoices : nonnegativeChoicesFit (k+1) k K)
    (hSigned : signedIdentityChoicesFit hk K)
    (f : (Quadrant (k+1) → Cantor) → (Quadrant (k+1) → ℕ))
    (combine : (Fin k → Cantor) → Cantor) (hc : Continuous combine) (hci : Function.Injective combine)
    (tag : ℕ → Cantor → Cantor) (hTag : ∀ m, Topology.IsEmbedding (tag m))
    (hRead : ∀ v, Continuous (fun z => packedTaggedOutput hk hI f combine tag z v))
    (reading : TaggedElementaryReading N (packedTaggedOutput hk hI f combine tag)) :
    ∃ (η : (ℕ → Cantor) → (Quadrant (k+1) → Cantor)) (a : Quadrant (k+1)),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel (k+1) Cantor (η r) (η s)) ∧
        (∀ r s, forward a (f (η r)) = forward a (f (η s))) := by
  let g := packedTaggedOutput hk hI f combine tag
  let defaults : ℕ → Cantor := fun _ _ => false
  let head := chosenHeadWords hI hRanks
  have hg : EvalTagsExtensional g := packedTaggedOutput_extensional hk hI f combine tag
  obtain ⟨a,a',hCrops⟩ := taggedSlide_uniform_crops hI hRanks hN reading hg defaults
  obtain ⟨depth,hDepth,hPrefix⟩ := exists_uniform_box_tag_depth (slideHeight K) hRead
  have hReg : TaggedFiniteReading (N := N) (evaluateTaggedTail g head defaults) (slideHeight K) depth :=
    taggedFiniteReading_of_prefix head defaults (slideHeight K) depth hPrefix
  obtain ⟨j,crop,hCollapse⟩ :=
    tagged_reference_collapse hk hN hI hBounds hChoices hSigned hCrops hReg hDepth
  let η := middleTagCopy (N := N) hI hBounds head j depth defaults combine tag
  refine ⟨η,crop,middleTagCopy_isEmbedding hI hBounds head j depth defaults combine hc hci tag hTag,
    middleTagCopy_reduces hI hBounds head j depth defaults combine hci tag (fun m => (hTag m).injective),?_⟩
  have hOutput (r : ℕ → Cantor) :
      evaluateTaggedTail (N := N) g head defaults
        (taggedReferenceTail hI hBounds (middleRawTags (N := N) hI hBounds j depth defaults r)) =
        f (η r) := by
    rw [evaluateTaggedReference_of_middleTags hI hBounds hg head j depth defaults r]
    unfold g packedTaggedOutput η middleTagCopy
    rw [read_plain_packedWords_assemble hk hI]
  have hEq (r : ℕ → Cantor) : forward crop (f (η r)) =
      forward crop (evaluateTaggedTail g head defaults (taggedReferenceTail (N := N) hI hBounds defaults)) := by
    have h := hCollapse _ defaults (middleRawTags_agree hI hBounds j depth defaults r)
    rwa [hOutput] at h
  exact fun r s => (hEq r).trans (hEq s).symm

theorem strict_of_cantorToCountableCollapse (d : ℕ)
    (hCollapse : ∀ f : (Quadrant d → Cantor) → (Quadrant d → ℕ),
      Measurable f →
      (∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) →
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
        (∀ r s, forward a (f (η r)) = forward a (f (η s)))) :
    BorelStrict (ShiftRel d ℕ) (ShiftRel d Cantor) := by
  refine ⟨shiftRel_nat_to_cantor d,?_⟩
  rintro ⟨f,hf,hRed⟩
  obtain ⟨η,a,_hEmb,hη,hEq⟩ := hCollapse f hf (fun x y => (hRed x y).mp)
  let r : ℕ → Cantor := fun _ _ => false
  let s : ℕ → Cantor := fun _ _ => true
  have hRelated : ShiftRel d ℕ (f (η r)) (f (η s)) := ⟨a,a,hEq r s⟩
  obtain ⟨n,hn⟩ := (hη r s).mpr ((hRed (η r) (η s)).mpr hRelated)
  have hBool := congrFun (hn n le_rfl) 0
  simp [r,s] at hBool

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTaggedEndpoint

-- BEGIN RETAINED MODULE ComparisonProof.TaggedReadingBridge
section





set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set

namespace HypersmoothCounterexamples.Comparisons

/-- Simultaneous reading of countably many discrete Borel tests. -/
def ParametricReading : Prop :=
  ∀ q : ℕ → Increasing × TesterTags → ℕ, (∀ j, Measurable (q j)) →
    ∃ M : Set ℕ, M.Infinite ∧ ∃ P : TagRectangle,
      ∀ j, ContinuousOn (q j) (RamseyCone M ×ˢ P.carrier)

theorem ParametricReading.countable {J : Type} [Countable J] [Nonempty J]
    (read : ParametricReading) (q : J → Increasing × TesterTags → ℕ) (h : ∀ j, Measurable (q j)) :
    ∃ M : Set ℕ, M.Infinite ∧ ∃ P : TagRectangle,
      ∀ j, ContinuousOn (q j) (RamseyCone M ×ˢ P.carrier) := by
  obtain ⟨e, he⟩ := exists_surjective_nat J
  obtain ⟨M, hM, P, hc⟩ := read (q ∘ e) (fun j => h (e j))
  exact ⟨M, hM, P, fun j => by obtain ⟨n, rfl⟩ := he j; exact hc n⟩

theorem packedTagInput_continuous {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (mark : Option (Fin k)) (P : TagRectangle) :
    Continuous (fun p : PackedSlideBox I mark × TesterTags =>
      (streamOfPackedBox hk hI mark p.1, fun m => P.embed m (p.2 m))) :=
  ((continuous_streamOfPackedBox hk hI mark).comp continuous_fst).prodMk
    (continuous_pi fun m => (P.embedding m).continuous.comp ((continuous_apply m).comp continuous_snd))

theorem packedTagInput_mapped {k : ℕ} (hk : 0 < k) {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (mark : Option (Fin k)) (P : TagRectangle) {M : Set ℕ}
    (hM : ∀ n j, (I n j : Set ℕ) ⊆ M) (p : PackedSlideBox I mark × TesterTags) :
    (streamOfPackedBox hk hI mark p.1, fun m => P.embed m (p.2 m)) ∈ RamseyCone M ×ˢ P.carrier :=
  ⟨streamOfPackedBox_mem hk hI mark p.1 hM, fun m => mem_range_self _⟩

theorem cantorCollapse_of_parametricReading (read : ParametricReading) {k : ℕ} (hk : 0 < k)
    (f : (Quadrant (k + 1) → Cantor) → Quadrant (k + 1) → ℕ) (hf : Measurable f)
    (hom : ∀ x y, ShiftRel (k + 1) Cantor x y → ShiftRel (k + 1) ℕ (f x) (f y)) :
    ∃ (η : (ℕ → Cantor) → (Quadrant (k + 1) → Cantor)) (a : Quadrant (k + 1)),
      Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel (k + 1) Cantor (η r) (η s)) ∧
      (∀ r s, forward a (f (η r)) = forward a (f (η s))) := by
  classical
  obtain ⟨combine, hcc, hci⟩ := exists_continuous_cantorArrayCode (Fin k)
  choose enum cut hm hc using fun j => exists_taggedPackedCropWitness hk j hcc hci hf hom
  let q : Fin k ⊕ Quadrant (k + 1) → Increasing × TesterTags → ℕ :=
    Sum.elim cut (fun v p => taggedPackedOutput hk none false combine f p v)
  have hqm (j : Fin k ⊕ Quadrant (k + 1)) : Measurable (q j) := by
    cases j with
    | inl i => exact hm i
    | inr v => exact (measurable_pi_apply v).comp (taggedPackedOutput_measurable hk none false hcc hf)
  obtain ⟨M, hM, P, readOn⟩ := read.countable q hqm
  obtain ⟨b, K, hb, hr, hchoices, hsigned⟩ := exists_signedIdentityChoices hk
  obtain ⟨I, hI, subM, _⟩ := selectSlideAlphabets (k := k) hM b (fun _ _ _ => True)
    (fun _ s => ⟨s.pool, subset_rfl, s.infinite_pool, True.intro⟩)
  let test (j : Fin k) (p : PackedSlideBox I (some j) × TesterTags) :=
    cut j (streamOfPackedBox hk hI (some j) p.1, fun m => P.embed m (p.2 m))
  have testCont (j : Fin k) : Continuous (test j) :=
    (readOn (.inl j)).comp_continuous (packedTagInput_continuous hk hI (some j) P)
      (packedTagInput_mapped hk hI (some j) P subM)
  letI (n : ℕ) (j l : Fin k) : Finite (IncreasingWord (I n l) (markedWidth (some j) n l)) :=
    increasingWord_finite _ _
  letI (n : ℕ) (j l : Fin k) : CompactSpace (IncreasingWord (I n l) (markedWidth (some j) n l)) :=
    Finite.compactSpace
  choose m depth prefixes using fun j => exists_uniform_word_tag_prefix (testCont j)
  have bound (j : Fin k) : ∃ B : ℕ, ∀ p : PackedSlideBox I (some j) × TesterTags, ∀ i,
      (enum j (test j p)).1 i ≤ B ∧ (enum j (test j p)).2 i ≤ B := by
    let depthAt (n : ℕ) := max (Finset.univ.sup (enum j n).1) (Finset.univ.sup (enum j n).2)
    obtain ⟨B, hB⟩ := bounded_continuous_nat_range
      ((continuous_of_discreteTopology : Continuous depthAt).comp (testCont j))
    refine ⟨B, fun p i => ⟨?_, ?_⟩⟩
    · exact (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_left _ _).trans (hB p))
    · exact (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_right _ _).trans (hB p))
  choose B hB using bound
  let N := max 1 (max (Finset.univ.sup m) (Finset.univ.sup B))
  let D := Finset.univ.sup depth
  let base : TesterTags := fun _ _ => false
  let frozen (r : TesterTags) : TesterTags := fun j => tagPrefix (base j) D (r j)
  let tag (j : ℕ) := P.embed j ∘ tagPrefix (base j) D
  let Q : TagRectangle := ⟨tag, fun j => (P.embedding j).comp (tagPrefix_embedding _ _)⟩
  let g := packedTaggedOutput hk hI f combine tag
  have gCont (v : Quadrant (k + 1)) : Continuous (fun z => g z v) := by
    have cp : ContinuousOn (q (.inr v)) (RamseyCone M ×ˢ Q.carrier) :=
      (readOn (.inr v)).mono (fun p h => ⟨h.1, fun j => by
        obtain ⟨x, hx⟩ := h.2 j
        exact ⟨tagPrefix (base j) D x, hx⟩⟩)
    have main : Continuous (fun z : PackedSlideBox I none × TesterTags =>
        q (.inr v) (streamOfPackedBox hk hI none z.1, fun i => Q.embed i (z.2 i))) :=
      cp.comp_continuous (packedTagInput_continuous hk hI none Q)
        (packedTagInput_mapped hk hI none Q subM)
    simpa only [q, Sum.elim_inr, Q, g, packedTaggedOutput, taggedPackedOutput] using main
  let W (j : Fin k) (w : PackedSlideBox I (some j)) := enum j (test j (w, frozen base))
  have reading : TaggedElementaryReading N g := by
    refine ⟨W, ?_, ?_, ?_⟩
    · intro j w i
      have hble : B j ≤ N := (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact ⟨(hB j _ i).1.trans hble, (hB j _ i).2.trans hble⟩
    · intro j w u hu
      have hml : m j ≤ N := (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact congrArg (enum j) (prefixes j w u _ _ (fun n hn => hu n (hn.trans_le hml)) (fun _ _ _ => rfl))
    · intro j w u r he
      let joined : PackedSlideBox I (some j) := fun n => joinShell j (he n)
      let z : Increasing × TesterTags :=
        (streamOfPackedBox hk hI (some j) joined, fun m => tag m (r m))
      have spec := hc j z
      have wd : cut j z = test j (joined, frozen base) := by
        apply prefixes j joined joined (frozen r) (frozen base) (fun _ _ => rfl)
        intro var p hp
        have hpd : p < D := hp.trans_le (Finset.le_sup (Finset.mem_univ j))
        rw [show frozen r var p = base var p from tagPrefix_agrees _ _ _ _ hpd,
          show frozen base var p = base var p from tagPrefix_agrees _ _ _ _ hpd]
      rw [wd] at spec
      unfold taggedPackedOutput z at spec
      rw [read_joinedShells hk hI j he false, read_joinedShells hk hI j he true] at spec
      simp only [Bool.false_eq_true, if_false, if_true] at spec
      dsimp only [W, g, packedTaggedOutput]
      rw [read_plain_packedWords_assemble hk hI, read_plain_packedWords_assemble hk hI]
      exact spec
  exact cantorToCountableCollapse_of_boxReading hk (le_max_left _ _) hI hb hr hchoices hsigned
    f combine hcc hci tag Q.embedding gCont reading

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.TaggedReadingBridge

-- BEGIN RETAINED MODULE ComparisonProof.ParametricReading
section



set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter Topology

namespace HypersmoothCounterexamples.Comparisons

structure ParametricStage (n : ℕ) where
  grid : TagGrid n
  stem : Finset ℕ
  pool : Set ℕ
  infinitePool : pool.Infinite
  aboveStem : Above stem pool

structure ParametricStageDecision {n : ℕ} (s : ParametricStage n)
    (C : Set (Increasing × TesterTags)) where
  grid : TagGrid n
  pool : Set ℕ
  pool_subset : pool ⊆ s.pool
  infinitePool : pool.Infinite
  refines : grid.coordinateRefines s.grid
  decided : ∀ a ⊆ s.stem, ∀ v, ProductRamseyDecision C a pool (grid.box v)

noncomputable def decideParametricStage (hom : ParametricHomogeneity)
    {n : ℕ} (s : ParametricStage n) {C : Set (Increasing × TesterTags)} (hC : MeasurableSet C) :
    ParametricStageDecision s C := by
  classical
  have existsDecision : Nonempty (ParametricStageDecision s C) := by
    obtain ⟨L, Q, hL, hInf, hQ, h⟩ := finiteProductRamseyDecisions hom hC s.grid s.pool s.infinitePool
      (s.stem.powerset ×ˢ (Finset.univ : Finset (TagGridAddress n))) (fun p hp => by
        have hsub := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
        exact fun i hi => s.aboveStem i (hsub hi))
    exact ⟨⟨Q, L, hL, hInf, hQ, fun a ha v => h (a,v) (Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr ha, Finset.mem_univ _⟩)⟩⟩
  exact Classical.choice existsDecision

noncomputable def ParametricStageDecision.nextInt {n : ℕ} {s : ParametricStage n}
    {C : Set (Increasing × TesterTags)} (D : ParametricStageDecision s C) : ℕ :=
  D.infinitePool.nonempty.choose

theorem ParametricStageDecision.nextInt_mem {n : ℕ} {s : ParametricStage n}
    {C : Set (Increasing × TesterTags)} (D : ParametricStageDecision s C) : D.nextInt ∈ D.pool :=
  D.infinitePool.nonempty.choose_spec

noncomputable def ParametricStageDecision.advance {n : ℕ} {s : ParametricStage n}
    {C : Set (Increasing × TesterTags)} (D : ParametricStageDecision s C) : ParametricStage (n + 1) := by
  classical
  refine ⟨D.grid.split, insert D.nextInt s.stem, D.pool ∩ Ioi D.nextInt,
    tail_infinite D.infinitePool _, ?_⟩
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hb.2
  · exact s.aboveStem a ha b (D.pool_subset hb.1)

theorem homogeneous_gives_parametricReading (hom : ParametricHomogeneity) : ParametricReading := by
  classical
  intro q hq
  let index : ℕ → ℕ × ℕ := Nat.unpair
  let C (n : ℕ) : Set (Increasing × TesterTags) := {p | q (index n).1 p = (index n).2}
  have hC (n : ℕ) : MeasurableSet (C n) := (measurableSet_singleton _).preimage (hq _)
  let S : (n : ℕ) → ParametricStage n := fun n => Nat.rec
    (motive := fun n => ParametricStage n)
    ⟨TagGrid.start TagRectangle.initial, ∅, univ, infinite_univ, by simp [Above]⟩
    (fun j s => (decideParametricStage hom s (hC j)).advance) n
  let D (n : ℕ) := decideParametricStage hom (S n) (hC n)
  let m (n : ℕ) := (D n).nextInt
  have stemStep (n : ℕ) : (S (n + 1)).stem = insert (m n) (S n).stem := rfl
  have poolStep (n : ℕ) : (S (n + 1)).pool = (D n).pool ∩ Ioi (m n) := rfl
  have hpool : Antitone (fun n => (S n).pool) := antitone_nat_of_succ_le fun n => by
    rw [poolStep]
    exact inter_subset_left.trans (D n).pool_subset
  have stems (n : ℕ) : (S n).stem = (Finset.range n).image m := by
    induction n with
    | zero => rfl
    | succ n ih => rw [stemStep, ih, Finset.range_add_one, Finset.image_insert]
  have picked (n : ℕ) : m n ∈ (S n).pool := (D n).pool_subset (D n).nextInt_mem
  have ord : StrictMono m := by
    intro i j hj
    have he : m i ∈ (S j).stem := by rw [stems]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hj, rfl⟩
    exact (S j).aboveStem _ he _ (picked j)
  let M := range m
  let T (n : ℕ) : TagGrid n := (D n).grid
  obtain ⟨P, inCell⟩ := tagGrid_limit T (fun n => (D (n + 1)).refines)
  refine ⟨M, infinite_range_of_injective ord.injective, P, fun j => ?_⟩
  let embed (r : TesterTags) : TesterTags := fun i => P.embed i (r i)
  have emb : Topology.IsEmbedding embed := by
    apply (continuous_pi fun i => (P.embedding i).continuous.comp (continuous_apply i)).isClosedEmbedding
      (fun x y h => funext fun i => (P.embedding i).injective (congrFun h i)) |>.isEmbedding
  have full : range embed = P.carrier := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      exact fun i => mem_range_self _
    · intro h
      choose t ht using h
      exact ⟨t, funext ht⟩
  let e (x : RamseyCone M × TesterTags) : Increasing × TesterTags := (x.1.val, embed x.2)
  have ei : Topology.IsEmbedding e := Topology.IsEmbedding.subtypeVal.prodMap emb
  have rng : range e = RamseyCone M ×ˢ P.carrier := by
    rw [← full]
    ext p
    rcases p with ⟨x,r⟩
    constructor
    · rintro ⟨⟨s,t⟩, hp⟩
      exact ⟨(congrArg Prod.fst hp) ▸ s.property, ⟨t, congrArg Prod.snd hp⟩⟩
    · rintro ⟨hx, t, rfl⟩
      exact ⟨(⟨x,hx⟩,t), rfl⟩
  rw [← rng, ← image_univ, ei.isInducing.continuousOn_image_iff, continuousOn_univ]
  let eval := q j ∘ e
  change Continuous eval
  apply continuous_iff_continuousAt.mpr
  intro x
  let n := Nat.pair j (eval x)
  have nIndex : index n = (j, eval x) := Nat.unpair_pair _ _
  let a := (S n).stem.filter (fun i => i ∈ range x.1.val.val)
  let v := tagAddress (n := n) x.2
  have hSub : a ⊆ (S n).stem := Finset.filter_subset _ _
  have coneMem (z : RamseyCone M) (h : ((S n).stem.filter fun i => i ∈ range z.val.val) = a) :
      z.val ∈ ramseyNeighborhood a (D n).pool := by
    constructor
    · intro i hi
      have hi' : i ∈ (S n).stem.filter fun i => i ∈ range z.val.val := by rwa [h]
      exact (Finset.mem_filter.mp hi').2
    · intro i hi
      obtain ⟨k, rfl⟩ := z.property hi
      by_cases hk : k < n
      · left
        rw [← h]
        exact Finset.mem_filter.mpr ⟨by rw [stems]; exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩, hi⟩
      · right
        have hh : n ≤ k := Nat.le_of_not_gt hk
        by_cases he : n = k
        · subst k
          exact (D n).nextInt_mem
        · have hp := hpool (show n + 1 ≤ k from by omega) (picked k)
          change m k ∈ (S (n + 1)).pool at hp
          rw [poolStep] at hp
          exact hp.1
  have inBox (z : RamseyCone M × TesterTags) (he : tagAddress (n := n) z.2 = v) :
      (e z).2 ∈ ((T n).box v).carrier := by
    intro i
    rw [← he]
    exact inCell z.2 n i
  have thisMem : e x ∈ ramseyNeighborhood a (D n).pool ×ˢ ((T n).box v).carrier :=
    ⟨coneMem x.1 rfl, inBox x rfl⟩
  have hColor : ramseyNeighborhood a (D n).pool ×ˢ ((T n).box v).carrier ⊆ C n := by
    rcases (D n).decided a hSub v with h | h
    · exact h
    · have bad := h thisMem
      exact (bad (by change q (index n).1 (e x) = (index n).2; simp only [nIndex, eval, Function.comp_apply])).elim
  let b := (S n).stem.sup (fun i => i + 1)
  have prefixEventually (i : ℕ) : ∀ᶠ z in nhds x, z.1.val.val i = x.1.val.val i :=
    (((continuous_apply i).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))).continuousAt)
      (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))
  have tagEventually (i : Fin n) : ∀ᶠ z in nhds x,
      z.2 (bitSchedule i.val) (Nat.unpair i.val).2 = v i :=
    (((continuous_apply (Nat.unpair i.val).2).comp ((continuous_apply (bitSchedule i.val)).comp
      continuous_snd)).continuousAt) (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))
  have closePrefix := (Filter.eventually_all_finite (finite_lt_nat b)).mpr fun i _ => prefixEventually i
  have closeTags := Filter.eventually_all.mpr tagEventually
  have const : ∀ᶠ z in nhds x, eval z = eval x := (closePrefix.and closeTags).mono fun z hz => by
    have ha : ((S n).stem.filter fun i => i ∈ range z.1.val.val) = a := by
      ext i
      simp only [a, Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      exact range_below_of_prefix (x := x.1.val) (y := z.1.val) (B := b) hz.1
        ((Nat.lt_succ_self _).trans_le (Finset.le_sup hi))
    have htag : tagAddress (n := n) z.2 = v := funext hz.2
    have h := hColor (show e z ∈ ramseyNeighborhood a (D n).pool ×ˢ ((T n).box v).carrier from
      ⟨coneMem z.1 ha, inBox z htag⟩)
    change q (index n).1 (e z) = (index n).2 at h
    simpa only [nIndex, eval, Function.comp_apply] using h
  exact continuousAt_const.congr (const.mono fun _ h => h.symm)

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.ParametricReading

-- BEGIN RETAINED MODULE ComparisonProof.FullShiftEndpoint
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem fullShiftHierarchy_of_parametricReading (read : ParametricReading)
    (d : ℕ) (hd : 2 ≤ d) :
    BorelStrict (ShiftRel d Bool) (ShiftRel d ℕ) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel d Cantor) ∧
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d Bool) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel (d + 1) Bool) ∧
    (∀ f : (Quadrant d → Cantor) → (Quadrant d → ℕ),
      Measurable f →
      (∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) →
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
          ∀ r s, forward a (f (η r)) = forward a (f (η s))) := by
  have collapse (f : (Quadrant d → Cantor) → (Quadrant d → ℕ)) (hf : Measurable f)
      (hom : ∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) :
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
          ∀ r s, forward a (f (η r)) = forward a (f (η s)) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    exact cantorCollapse_of_parametricReading read (by omega) f hf hom
  have finite := finite_alphabet_separation.{0}.2.1 d hd
  have countable := strict_of_cantorToCountableCollapse d collapse
  have lift : BorelReducible (ShiftRel d Cantor) (ProdRel (ShiftRel d Cantor) E1) :=
    ⟨fun x => (x, fun _ _ => false), measurable_id.prodMk measurable_const,
      fun _ _ => ⟨fun e => ⟨e, 0, fun _ _ => rfl⟩, fun e => e.1⟩⟩
  have successor := lift.trans (cantorProductToBinary d (by omega))
  have middle := countable.1.trans successor
  exact ⟨finite, countable, successor,
    ⟨finite.1.trans middle, fun h => countable.2 (successor.trans (h.trans finite.1))⟩,
    ⟨middle, fun h => countable.2 (successor.trans h)⟩, collapse⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.FullShiftEndpoint

-- BEGIN RETAINED MODULE Solutions.ComparisonFullShift
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem fullShiftHierarchy (d : ℕ) (hd : 2 ≤ d) :
    BorelStrict (ShiftRel d Bool) (ShiftRel d ℕ) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel d Cantor) ∧
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d Bool) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel (d + 1) Bool) ∧
    (∀ f : (Quadrant d → Cantor) → (Quadrant d → ℕ),
      Measurable f →
      (∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) →
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
          ∀ r s, forward a (f (η r)) = forward a (f (η s))) :=
  fullShiftHierarchy_of_parametricReading (homogeneous_gives_parametricReading parametricHomogeneity) d hd

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE Solutions.ComparisonFullShift

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples in
theorem solution
    (d : ℕ) (hd : 2 ≤ d) :
    BorelStrict (ShiftRel d Bool) (ShiftRel d ℕ) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel d Cantor) ∧
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d Bool) (ShiftRel (d + 1) Bool) ∧
    BorelStrict (ShiftRel d ℕ) (ShiftRel (d + 1) Bool) ∧
    (∀ f : (Quadrant d → Cantor) → (Quadrant d → ℕ),
      Measurable f →
      (∀ x y, ShiftRel d Cantor x y → ShiftRel d ℕ (f x) (f y)) →
      ∃ (η : (ℕ → Cantor) → (Quadrant d → Cantor)) (a : Quadrant d),
        Topology.IsEmbedding η ∧ (∀ r s, E1 r s ↔ ShiftRel d Cantor (η r) (η s)) ∧
          ∀ r s, forward a (f (η r)) = forward a (f (η s))) := by
  exact HypersmoothCounterexamples.Comparisons.fullShiftHierarchy d hd

#print axioms solution
