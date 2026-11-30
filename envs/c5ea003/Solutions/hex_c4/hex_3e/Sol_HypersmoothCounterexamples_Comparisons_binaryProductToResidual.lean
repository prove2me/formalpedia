-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.binaryProductToResidual
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T16:39:30.931998+00:00
-- url     : https://prove2.me/submissions/1a870b9e-9bf8-4dc9-8bb9-a5af2124e7c9

import Definitions.hex_10.hex_77.Def_Hypersmooth20261125
import Definitions.hex_ab.hex_0d.Def_QuadrantComparisons20261127
import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Countable.Basic
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Encodable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Continuous

-- BEGIN COMPLETE MODULE HypersmoothProof.Foundations
section
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem Smooth.equivalence {X : Type*} [MeasurableSpace X] {E : X → X → Prop}
    (hE : Smooth E) : Equivalence E := by
  obtain ⟨q, _, hq⟩ := hE
  exact ⟨fun x => (hq x x).mpr rfl, fun h => (hq _ _).mpr ((hq _ _).mp h).symm,
    fun h h' => (hq _ _).mpr (((hq _ _).mp h).trans ((hq _ _).mp h'))⟩

theorem Smooth.pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {D : Y → Y → Prop} (hD : Smooth D) :
    Smooth (fun x y => D (f x) (f y)) := by
  obtain ⟨q, hq, hclass⟩ := hD
  exact ⟨q ∘ f, hq.comp hf, fun x y => hclass (f x) (f y)⟩

theorem hypersmooth_of_borelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {D : Y → Y → Prop} (hED : BorelReducible E D)
    (hD : Hypersmooth D) : Hypersmooth E := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨F, hF, hmono, hunion⟩ := hD
  exact ⟨fun n x y => F n (f x) (f y), fun n => (hF n).pullback hf,
    fun n x y => hmono n (f x) (f y), fun x y => (hred x y).trans (hunion (f x) (f y))⟩

theorem BorelReducible.trans {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {D : Y → Y → Prop} {F : Z → Z → Prop}
    (hED : BorelReducible E D) (hDF : BorelReducible D F) : BorelReducible E F := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨g, hg, hred'⟩ := hDF
  exact ⟨g ∘ f, hg.comp hf, fun x y => (hred x y).trans (hred' (f x) (f y))⟩

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.Foundations

-- BEGIN COMPLETE MODULE ComparisonProof.Core
section
                                               
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem forward_add_eq {I A : Type*} [AddSemigroup I] (a b : I) (x : I → A) :
    forward a (forward b x) = forward (a + b) x := by
  funext v
  exact congrArg x (add_assoc v a b)

theorem commonFuture_refl {I A : Type*} [AddZeroClass I] (x : I → A) :
    CommonFuture x x :=
  ⟨0, 0, rfl⟩

theorem commonFuture_symm {I A : Type*} [Add I] {x y : I → A}
    (h : CommonFuture x y) : CommonFuture y x := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.symm⟩

theorem commonFuture_trans {I A : Type*} [AddCommSemigroup I] {x y z : I → A}
    (hxy : CommonFuture x y) (hyz : CommonFuture y z) : CommonFuture x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨c + a, b + d, ?_⟩
  calc
    forward (c + a) x = forward c (forward a x) := (forward_add_eq c a x).symm
    _ = forward c (forward b y) := congrArg (forward c) hab
    _ = forward b (forward c y) := by rw [forward_add_eq, forward_add_eq, add_comm c b]
    _ = forward b (forward d z) := congrArg (forward b) hcd
    _ = forward (b + d) z := forward_add_eq b d z

theorem commonFuture_of_forward {I A : Type*} [AddMonoid I] (a : I) (x : I → A) :
    CommonFuture x (forward a x) := by
  refine ⟨a, 0, ?_⟩
  funext i
  simp [forward]

theorem commonFuture_pad {I A : Type*} [AddCommSemigroup I] {a b : I} {x y : I → A}
    (h : forward a x = forward b y) (v : I) :
    forward (a + v) x = forward (b + v) y := by
  rw [add_comm a v, add_comm b v, ← forward_add_eq, ← forward_add_eq, h]

theorem forward_continuous {I A : Type*} [Add I] [TopologicalSpace A] (a : I) :
    Continuous (forward (A := A) a) :=
  continuous_pi fun v => continuous_apply (v + a)

theorem forward_measurable {I A : Type*} [Add I] [MeasurableSpace A] (a : I) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)

theorem commonFuture_measurableSet {I A : Type*} [Add I] [Countable I]
    [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (I → A) × (I → A) | CommonFuture p.1 p.2} := by
  classical
  let sets (a b : I) : Set ((I → A) × (I → A)) :=
    ⋂ v : I, {p | p.1 (v + a) = p.2 (v + b)}
  have key : {p : (I → A) × (I → A) | CommonFuture p.1 p.2} = ⋃ a, ⋃ b, sets a b := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, sets, Set.mem_iInter]
    exact ⟨fun ⟨a, b, hab⟩ => ⟨a, b, congrFun hab⟩, fun ⟨a, b, hab⟩ => ⟨a, b, funext hab⟩⟩
  rw [key]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iInter fun v =>
      measurableSet_eq_fun ((measurable_pi_apply (v + a)).comp measurable_fst)
        ((measurable_pi_apply (v + b)).comp measurable_snd)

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

theorem borelReducible_product_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {E : X → X → Prop} {F : Y → Y → Prop} (G : Z → Z → Prop)
    (h : BorelReducible E F) : BorelReducible (ProdRel E G) (ProdRel F G) := by
  obtain ⟨f, hmf, hred⟩ := h
  exact ⟨fun p => (f p.1, p.2), (hmf.comp measurable_fst).prodMk measurable_snd,
    fun x y => and_congr (hred x.1 y.1) Iff.rfl⟩

theorem borelReducible_to_product_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) (y : Y) (hy : F y y) :
    BorelReducible E (ProdRel E F) := by
  refine ⟨fun x => (x, y), measurable_id.prodMk measurable_const, ?_⟩
  intro a b
  exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩

theorem borelReducible_from_subtype {X : Type*} [MeasurableSpace X] (P : Set X)
    (E : X → X → Prop) :
    BorelReducible (fun x y : P => E x.val y.val) E :=
  ⟨Subtype.val, measurable_subtype_coe, fun _ _ => Iff.rfl⟩

theorem borelReducible_sum_map {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    {E : X → X → Prop} {F : Y → Y → Prop} {E' : X' → X' → Prop} {F' : Y' → Y' → Prop}
    (hE : BorelReducible E E') (hF : BorelReducible F F') :
    BorelReducible (SumRel E F) (SumRel E' F') := by
  obtain ⟨f, hf, hrf⟩ := hE
  obtain ⟨g, hg, hrg⟩ := hF
  refine ⟨Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g),
    (measurable_inl.comp hf).sumElim (measurable_inr.comp hg), ?_⟩
  intro a b
  cases a <;> cases b
  · exact hrf _ _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact hrg _ _

theorem shiftRel_nat_to_cantor (d : ℕ) : BorelReducible (ShiftRel d ℕ) (ShiftRel d Cantor) := by
  let code (n : ℕ) : Cantor := fun k => decide (k = n)
  have hInj : Function.Injective code := by
    intro n m h
    have h' := congrFun h n
    simp [code] at h'
    exact h'
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem shiftRel_bool_to_nat (d : ℕ) : BorelReducible (ShiftRel d Bool) (ShiftRel d ℕ) := by
  let code : Bool → ℕ := fun x => if x then 1 else 0
  have hInj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code]
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem strongResidual_disagreements_of_disagreements
    {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasStrongResidualDisagreements x) : HasResidualDisagreements x := by
  intro normal hn h hh _
  exact hx normal hn h hh

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.Core

-- BEGIN COMPLETE MODULE ComparisonProof.LatticeBasics
section
                           
                                                      
                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def natLattice {d : ℕ} (a : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ)

def positivePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (h i).toNat

theorem natLattice_add {d : ℕ} (a b : Quadrant d) :
    natLattice (a + b) = natLattice a + natLattice b := by
  funext i
  exact Int.natCast_add (a i) (b i)

theorem natLattice_injective (d : ℕ) : Function.Injective (@natLattice d) := by
  intro a b h
  funext i
  exact Int.ofNat.inj (congrFun h i)

theorem positivePart_sub_negativePart {d : ℕ} (h : Fin d → ℤ) :
    natLattice (positivePart h) - natLattice (positivePart (-h)) = h := by
  funext i
  change ((h i).toNat : ℤ) - ((-h i).toNat : ℤ) = h i
  omega

theorem cropDifference_ne_zero {d : ℕ} {a b : Quadrant d} (hab : a ≠ b) :
    cropDifference a b ≠ 0 := by
  intro he
  apply hab
  funext i
  have hi := congrFun he i
  change (a i : ℤ) - (b i : ℤ) = 0 at hi
  omega

theorem positivePart_cropDifference {d : ℕ} (a b : Quadrant d) :
    (fun i => min (a i) (b i)) + positivePart (cropDifference a b) = a := by
  funext i
  change min (a i) (b i) + ((a i : ℤ) - (b i : ℤ)).toNat = a i
  omega

theorem negativePart_cropDifference {d : ℕ} (a b : Quadrant d) :
    (fun i => min (a i) (b i)) + positivePart (-cropDifference a b) = b := by
  funext i
  change min (a i) (b i) + (-((a i : ℤ) - (b i : ℤ))).toNat = b i
  omega

theorem not_disagrees_past_crops {d : ℕ} {A : Type*} {x : Quadrant d → A}
    {a b u : Quadrant d} (h : forward a x = forward b x) (hu : ∀ i, min (a i) (b i) ≤ u i) :
    ¬ Disagrees x (cropDifference a b) u := by
  let v : Quadrant d := fun i => u i - min (a i) (b i)
  have hbase : v + (fun i => min (a i) (b i)) = u := by
    funext i
    exact Nat.sub_add_cancel (hu i)
  have ha : v + a = u + positivePart (cropDifference a b) := by
    calc
      v + a = v + ((fun i => min (a i) (b i)) + positivePart (cropDifference a b)) :=
        congrArg (v + ·) (positivePart_cropDifference a b).symm
      _ = u + positivePart (cropDifference a b) := by rw [← add_assoc, hbase]
  have hb : v + b = u + positivePart (-cropDifference a b) := by
    calc
      v + b = v + ((fun i => min (a i) (b i)) + positivePart (-cropDifference a b)) :=
        congrArg (v + ·) (negativePart_cropDifference a b).symm
      _ = u + positivePart (-cropDifference a b) := by rw [← add_assoc, hbase]
  exact not_not_intro (by simpa only [forward, ha, hb] using congrFun h v)

theorem free_cofinal_disagreements {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) {h : Fin d → ℤ} (hh : h ≠ 0) :
    IsCofinal (Disagrees x h) := by
  classical
  intro n
  by_contra! hnone
  let start : Quadrant d := fun _ => n
  have he : forward (start + positivePart h) x = forward (start + positivePart (-h)) x := by
    funext v
    have hv : ∀ i, n ≤ (v + start) i := fun i => Nat.le_add_left n (v i)
    have eq : x ((v + start) + positivePart h) = x ((v + start) + positivePart (-h)) :=
      not_ne_iff.mp (hnone (v + start) hv)
    simpa only [forward, add_assoc] using eq
  have parts : positivePart h = positivePart (-h) :=
    add_left_cancel (hx he)
  apply hh
  rw [← positivePart_sub_negativePart h, parts, sub_self]

theorem exists_twoSidedNormal {d : ℕ} (hd : 2 ≤ d) :
    ∃ L : Fin d → ℤ, TwoSidedNormal L := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, ?_, ?_⟩
  · exact ⟨i, by simp⟩
  · exact ⟨j, by simp [hij.symm]⟩

theorem strongResidual_free {d : ℕ} {A : Type*} (hd : 2 ≤ d)
    {x : Quadrant d → A} (hx : HasStrongResidualDisagreements x) :
    HasFreeTranslates x := by
  intro a b he
  by_contra hne
  obtain ⟨L, hL⟩ := exists_twoSidedNormal hd
  obtain ⟨m, hm⟩ := hx L hL _ (cropDifference_ne_zero hne)
  let n := Finset.univ.sup fun i => min (a i) (b i)
  obtain ⟨u, hu, _, hud⟩ := hm n
  have hmin (i : Fin d) : min (a i) (b i) ≤ n :=
    Finset.le_sup (f := fun j => min (a j) (b j)) (Finset.mem_univ i)
  exact not_disagrees_past_crops he (fun i => le_trans (hmin i) (hu i)) hud

theorem strongResidual_to_residual {d : ℕ} (hd : 2 ≤ d) :
    BorelReducible (StrongResidualRel d) (ResidualRel d) := by
  refine ⟨fun x => ⟨x.val, strongResidual_free hd x.property,
    strongResidual_disagreements_of_disagreements x.property⟩, ?_, fun _ _ => Iff.rfl⟩
  exact measurable_subtype_coe.subtype_mk

theorem normalValue_add {d : ℕ} (L a b : Fin d → ℤ) :
    NormalValue L (a + b) = NormalValue L a + NormalValue L b := by
  simp [NormalValue, mul_add, Finset.sum_add_distrib]

theorem normalValue_mul {d : ℕ} (L a : Fin d → ℤ) (k : ℤ) :
    NormalValue L (fun i => k * a i) = k * NormalValue L a := by
  rw [NormalValue, NormalValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem twoSidedNormal_positive_ray {d : ℕ} {L : Fin d → ℤ}
    (hL : TwoSidedNormal L) :
    ∃ p : Quadrant d, (∀ i, 0 < p i) ∧ NormalValue L (natLattice p) = 0 := by
  classical
  let pos (i : Fin d) : ℤ := max (L i) 0
  let neg (i : Fin d) : ℤ := max (-L i) 0
  let P := ∑ i, pos i
  let N := ∑ i, neg i
  have hP : 0 < P := by
    obtain ⟨i, hi⟩ := hL.1
    exact lt_of_lt_of_le (lt_of_lt_of_le hi (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => le_max_right (L j) 0) (Finset.mem_univ i))
  have hN : 0 < N := by
    obtain ⟨i, hi⟩ := hL.2
    have hni : 0 < -L i := by omega
    exact lt_of_lt_of_le (lt_of_lt_of_le hni (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => le_max_right (-L j) 0) (Finset.mem_univ i))
  let v : Fin d → ℤ := fun i => if 0 < L i then N else P
  have hv (i : Fin d) : 0 < v i := by
    dsimp [v]
    split <;> assumption
  have hvNat (i : Fin d) : 0 < (v i).toNat := by
    have h := hv i
    omega
  refine ⟨fun i => (v i).toNat, hvNat, ?_⟩
  have cast : natLattice (fun i => (v i).toNat) = v :=
    funext fun i => Int.toNat_of_nonneg (le_of_lt (hv i))
  rw [cast]
  calc
    NormalValue L v = ∑ i, (pos i * N - neg i * P) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < L i
      · have h' : -L i ≤ 0 := by omega
        simp [v, h, pos, neg, max_eq_left (le_of_lt h), max_eq_right h']
      · have h0 : L i ≤ 0 := by omega
        have h' : 0 ≤ -L i := by omega
        simp [v, h, pos, neg, max_eq_right h0, max_eq_left h']
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change P * N - N * P = 0
      ring

theorem cofinal_finite_disjunction {d : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → Quadrant d → Prop} (h : IsCofinal fun u => ∃ i, P i u) :
    ∃ i, IsCofinal (P i) := by
  classical
  by_contra hn
  have bounds (i : ι) : ∃ b : ℕ, ∀ u : Quadrant d, (∀ j, b ≤ u j) → ¬ P i u := by
    have hi : ¬ IsCofinal (P i) := fun hp => hn ⟨i, hp⟩
    unfold IsCofinal at hi
    push_neg at hi
    exact hi
  choose b hb using bounds
  obtain ⟨u, hu, i, hui⟩ := h (Finset.univ.sup b)
  exact hb i u (fun j => le_trans (Finset.le_sup (Finset.mem_univ i)) (hu j)) hui

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.LatticeBasics

-- BEGIN COMPLETE MODULE ComparisonProof.SiteAxis
section
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def axisSite {d : ℕ} (i : Fin d) (n : ℕ) : Quadrant d :=
  fun j => if j = i then n else 0

@[simp] theorem axisSite_zero {d : ℕ} (i : Fin d) : axisSite i 0 = 0 := by
  funext j
  simp [axisSite]

theorem axisSite_add {d : ℕ} (i : Fin d) (n m : ℕ) :
    axisSite i n + axisSite i m = axisSite i (n + m) := by
  funext j
  by_cases h : j = i <;> simp [axisSite, h]

theorem axisSite_ne_zero {d : ℕ} (i : Fin d) {n : ℕ} (hn : n ≠ 0) :
    axisSite i n ≠ 0 := by
  intro e
  apply hn
  simpa [axisSite] using congrFun e i

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SiteAxis

-- BEGIN COMPLETE MODULE ComparisonProof.PolygonClock
section
                               

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev SiteLattice (d : ℕ) := Fin d → ℤ

/-- Extra dimensions for the polygon code. The lattice embedding determines
the translation rule, and each specified boundary ray stabilizes the clock. -/
structure PolygonClock (r : ℕ) where
  embed : SiteLattice r →+ SiteLattice (r + 2)
  embed_injective : Function.Injective embed
  time : Quadrant (r + 2) → Quadrant r
  translate :
    ∀ a b v, natLattice a - natLattice b = embed v →
      natLattice (time a) - natLattice (time b) = v
  grows : ∀ m : ℕ, ∃ n : ℕ, ∀ a, (∀ i, n ≤ a i) → ∀ j, m ≤ time a j
  axis : Fin (r + 2)
  axis_escape : ∀ k : ℤ, k ≠ 0 → k • natLattice (axisSite axis 1) ∉ embed.range
  axis_stable : ∀ a, ∃ (s : Quadrant r) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → time (a + n • axisSite axis 1) = s
  axis_zero : ∀ n : ℕ, time (n • axisSite axis 1) = 0
  positive_escape :
    ∀ L : Fin (r + 2) → ℤ, TwoSidedNormal L →
      ∃ p : Quadrant (r + 2), (∀ i, 0 < p i) ∧ NormalValue L (natLattice p) = 0 ∧
        ∀ k : ℤ, k ≠ 0 → k • natLattice p ∉ embed.range
  level_stable :
    ∀ L : Fin (r + 2) → ℤ, TwoSidedNormal L →
      ∃ p : Quadrant (r + 2), NormalValue L (natLattice p) = 0 ∧
        (∀ k : ℤ, k ≠ 0 → k • natLattice p ∉ embed.range) ∧
        ∀ a, ∃ (s : Quadrant r) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → time (a + n • p) = s

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.PolygonClock

-- BEGIN COMPLETE MODULE ComparisonProof.FreshTable
section
                            
                                      
                                    
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private structure Prescription (K A : Type*) where
  used : Finset K
  value : K → A

private noncomputable def prescribe {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) : Prescription K A := by
  classical
  exact {
    used := old.used ∪ Finset.univ.image sites
    value := fun x => if h : ∃ i, sites i = x then labels (Classical.choose h) else old.value x
  }

private theorem prescribe_preserves {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hfresh : ∀ i, sites i ∉ old.used) :
    ∀ x ∈ old.used, x ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value x = old.value x := by
  classical
  intro x hx
  have h : ¬ ∃ i, sites i = x := by
    rintro ⟨i, rfl⟩
    exact hfresh i hx
  exact ⟨by simp [prescribe, hx], by simp [prescribe, h]⟩

private theorem prescribe_contains {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hinj : Function.Injective sites) (i : Fin r) :
    sites i ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value (sites i) = labels i := by
  classical
  have ex : ∃ j, sites j = sites i := ⟨i, rfl⟩
  have choose_eq : Classical.choose ex = i := hinj (Classical.choose_spec ex)
  exact ⟨by simp [prescribe], by simp [prescribe, ex, choose_eq]⟩

private theorem exists_fresh_index {K : Type*} {r : ℕ} (sites : ℕ → Fin r → K)
    (his : ∀ i, Function.Injective (fun n => sites n i))
    (used : Finset K) (bound : ℕ) :
    ∃ n ≥ bound, ∀ i, sites n i ∉ used := by
  classical
  let bad : Set ℕ := ⋃ i : Fin r, (fun n => sites n i) ⁻¹' (used : Set K)
  have hf : bad.Finite := by
    exact Set.finite_iUnion (fun i => used.finite_toSet.preimage (his i).injOn)
  let N := max bound (hf.toFinset.sup id + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro i hi
  have hN : N ∈ bad := Set.mem_iUnion.mpr ⟨i, hi⟩
  have hsup : N ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hN)
  have hn : hf.toFinset.sup id + 1 ≤ N := le_max_right _ _
  omega

set_option maxHeartbeats 600000 in
/-- Realize countably many requirements arbitrarily far along their rays.
Each request prescribes finitely many labels at distinct sites, with every
one of those sites visiting each fixed location at most once along the ray. -/
theorem exists_table_of_fresh_requests {K D A : Type*} [Countable D] [Nonempty A]
    {r : ℕ} (sites : D → ℕ → Fin r → K) (labels : D → Fin r → A)
    (distinct : ∀ d n, Function.Injective (sites d n))
    (injRay : ∀ d i, Function.Injective (fun n => sites d n i)) :
    ∃ read : K → A, ∀ d b, ∃ n ≥ b, ∀ i, read (sites d n i) = labels d i := by
  classical
  letI : Encodable D := Encodable.ofCountable D
  let dflt : A := Classical.choice (inferInstance : Nonempty A)
  let request : ℕ → Option (D × ℕ) := Encodable.decode
  let pick (state : Prescription K A) (q : D × ℕ) :=
    Classical.choose (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  have pick_ok (state : Prescription K A) (q : D × ℕ) :
      q.2 ≤ pick state q ∧ ∀ i, sites q.1 (pick state q) i ∉ state.used :=
    Classical.choose_spec (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  let advance (k : ℕ) (state : Prescription K A) : Prescription K A :=
    match request k with
    | none => state
    | some q => prescribe state (sites q.1 (pick state q)) (labels q.1)
  let stage : ℕ → Prescription K A := Nat.rec ⟨∅, fun _ => dflt⟩ advance
  have extend (k : ℕ) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage (k + 1)).used ∧ (stage (k + 1)).value x = (stage k).value x := by
    change x ∈ (advance k (stage k)).used ∧
      (advance k (stage k)).value x = (stage k).value x
    cases h : request k with
    | none => simp [advance, h, hx]
    | some q =>
      simpa [advance, h] using
        prescribe_preserves (stage k) (sites q.1 (pick (stage k) q)) (labels q.1)
          (pick_ok (stage k) q).2 x hx
  have stable {k l : ℕ} (hkl : k ≤ l) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage l).used ∧ (stage l).value x = (stage k).value x := by
    induction hkl with
    | refl => exact ⟨hx, rfl⟩
    | @step n hkn ih =>
      obtain ⟨hn, eq⟩ := ih
      obtain ⟨hn', eq'⟩ := extend n hn
      exact ⟨hn', eq'.trans eq⟩
  let read (x : K) : A :=
    if h : ∃ k, x ∈ (stage k).used then (stage (Classical.choose h)).value x else dflt
  have read_eq {k : ℕ} {x : K} (hx : x ∈ (stage k).used) :
      read x = (stage k).value x := by
    have hsome : ∃ i, x ∈ (stage i).used := ⟨k, hx⟩
    change (if h : ∃ i, x ∈ (stage i).used then (stage (Classical.choose h)).value x
      else dflt) = (stage k).value x
    rw [dif_pos hsome]
    let i := Classical.choose hsome
    have hi : x ∈ (stage i).used := Classical.choose_spec hsome
    exact (le_total k i).elim (fun h => (stable h hx).2) (fun h => (stable h hi).2.symm)
  refine ⟨read, ?_⟩
  intro d b
  let q : D × ℕ := (d, b)
  let k := Encodable.encode q
  have hk : request k = some q := Encodable.encodek q
  refine ⟨pick (stage k) q, (pick_ok (stage k) q).1, ?_⟩
  intro i
  obtain ⟨hi, hs⟩ := prescribe_contains (stage k)
    (sites d (pick (stage k) q)) (labels d) (distinct d _) i
  have hstage : stage (k + 1) =
      prescribe (stage k) (sites d (pick (stage k) q)) (labels d) := by
    change advance k (stage k) = _
    simp only [advance, hk]
    rfl
  have hmem : sites d (pick (stage k) q) i ∈ (stage (k + 1)).used := by
    rw [hstage]
    exact hi
  exact (read_eq (k := k + 1) hmem).trans (by rw [hstage]; exact hs)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FreshTable

-- BEGIN COMPLETE MODULE ComparisonProof.RayTables
section
                                 
                                                  
                              

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def InfiniteRay {G : Type*} [AddCommGroup G] (q : G) : Prop :=
  Function.Injective fun n : ℕ => n • q

private abbrev ReadRequest (G : Type*) [AddCommGroup G] :=
  {w : G × G × ℕ // InfiniteRay w.2.1}

private abbrev MarkerRequest (G : Type*) [AddCommGroup G] :=
  {w : G × G × G // InfiniteRay w.2.1 ∧ w.2.2 ≠ 0}

theorem exists_rayTables (G : Type*) [AddCommGroup G] [Countable G] :
    ∃ (read : G → ℕ) (marker : G → Bool),
      (∀ g q, InfiniteRay q → ∀ (j lower : ℕ), ∃ n ≥ lower, read (g + n • q) = j) ∧
      (∀ g q, InfiniteRay q → ∀ t, t ≠ 0 → ∀ lower : ℕ,
        ∃ n ≥ lower, marker (g + n • q) ≠ marker (g + n • q + t)) := by
  classical
  let slots (w : ReadRequest G) (n : ℕ) (_ : Fin 1) := w.val.1 + n • w.val.2.1
  let tags (w : ReadRequest G) (_ : Fin 1) := w.val.2.2
  have hs (w : ReadRequest G) (n : ℕ) : Function.Injective (slots w n) :=
    fun _ _ _ => Subsingleton.elim _ _
  have hi (w : ReadRequest G) (i : Fin 1) : Function.Injective (fun n => slots w n i) :=
    fun _ _ h => w.property (add_left_cancel h)
  obtain ⟨read, hr⟩ := exists_table_of_fresh_requests slots tags hs hi
  let pts (w : MarkerRequest G) (n : ℕ) (i : Fin 2) :=
    w.val.1 + n • w.val.2.1 + if i = 0 then 0 else w.val.2.2
  let values (_ : MarkerRequest G) (i : Fin 2) : Bool := decide (i = 0)
  have hpts (w : MarkerRequest G) (n : ℕ) : Function.Injective (pts w n) := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · have eq : (0 : G) = w.val.2.2 := by
        apply add_left_cancel (a := w.val.1 + n • w.val.2.1)
        simpa [pts] using he
      exact (w.property.2 eq.symm).elim
    · have eq : w.val.2.2 = (0 : G) := by
        apply add_left_cancel (a := w.val.1 + n • w.val.2.1)
        simpa [pts] using he
      exact (w.property.2 eq).elim
    · rfl
  have hi' (w : MarkerRequest G) (i : Fin 2) : Function.Injective (fun n => pts w n i) := by
    intro n m he
    change w.val.1 + n • w.val.2.1 + (if i = 0 then 0 else w.val.2.2) =
      w.val.1 + m • w.val.2.1 + (if i = 0 then 0 else w.val.2.2) at he
    exact w.property.1 (add_left_cancel (add_right_cancel he))
  obtain ⟨marker, hm⟩ := exists_table_of_fresh_requests pts values hpts hi'
  refine ⟨read, marker, ?_, ?_⟩
  · intro g q hh j lower
    let req : ReadRequest G := ⟨(g, q, j), hh⟩
    obtain ⟨n, hl, h⟩ := hr req lower
    exact ⟨n, hl, h 0⟩
  · intro g q hh t ht lower
    let req : MarkerRequest G := ⟨(g, q, t), hh, ht⟩
    obtain ⟨n, hl, h⟩ := hm req lower
    refine ⟨n, hl, ?_⟩
    have first : marker (g + n • q) = true := by simpa [pts, values, req] using h 0
    have second : marker (g + n • q + t) = false := by simpa [pts, values, req] using h 1
    rw [first, second]
    decide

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
-- END COMPLETE MODULE ComparisonProof.RayTables

-- BEGIN COMPLETE MODULE ComparisonProof.PolygonProjection
section
                                   
                                
                                             

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev PolygonGroup {r : ℕ} (C : PolygonClock r) :=
  SiteLattice (r + 2) ⧸ C.embed.range

def PolygonClock.projectLattice {r : ℕ} (C : PolygonClock r) :
    SiteLattice (r + 2) →+ PolygonGroup C :=
  QuotientAddGroup.mk' C.embed.range

def PolygonClock.project {r : ℕ} (C : PolygonClock r) (a : Quadrant (r + 2)) :
    PolygonGroup C := C.projectLattice (natLattice a)

theorem natLattice_nsmul {d : ℕ} (n : ℕ) (a : Quadrant d) :
    natLattice (n • a) = n • natLattice a := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    rfl
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, natLattice_add, ih]

theorem PolygonClock.project_add {r : ℕ} (C : PolygonClock r) (a b : Quadrant (r + 2)) :
    C.project (a + b) = C.project a + C.project b := by
  simp [PolygonClock.project, natLattice_add]

theorem PolygonClock.project_zero {r : ℕ} (C : PolygonClock r) : C.project 0 = 0 := by
  change C.projectLattice 0 = 0
  exact C.projectLattice.map_zero

theorem PolygonClock.project_nsmul {r : ℕ} (C : PolygonClock r) (n : ℕ) (a : Quadrant (r + 2)) :
    C.project (n • a) = n • C.project a := by
  change C.projectLattice (natLattice (n • a)) = n • C.projectLattice (natLattice a)
  rw [natLattice_nsmul, map_nsmul]

theorem PolygonClock.project_eq_iff {r : ℕ} (C : PolygonClock r) (a b : Quadrant (r + 2)) :
    C.project a = C.project b ↔ ∃ v, C.embed v = natLattice a - natLattice b :=
  QuotientAddGroup.eq_iff_sub_mem

theorem PolygonClock.infiniteRay {r : ℕ} (C : PolygonClock r) (p : Quadrant (r + 2))
    (escape : ∀ k : ℤ, k ≠ 0 → k • natLattice p ∉ C.embed.range) :
    InfiniteRay (C.project p) := by
  intro n m e
  by_contra neq
  have nz : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
  have he : C.project (n • p) = C.project (m • p) := by
    simpa only [C.project_nsmul] using e
  obtain ⟨v, hv⟩ := (C.project_eq_iff _ _).mp he
  apply escape ((n : ℤ) - (m : ℤ)) nz
  refine ⟨v, hv.trans ?_⟩
  rw [natLattice_nsmul, natLattice_nsmul]
  funext i
  simp [sub_mul, zsmul_eq_mul, nsmul_eq_mul, Pi.smul_apply]

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.PolygonProjection

-- BEGIN COMPLETE MODULE ComparisonProof.PolygonCode
section
                                        

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A marker track on the quotient lattice and a real-valued clock observation. -/
def polygonCode {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) (code : (Quadrant r → Cantor) → Cantor)
    (x : Quadrant r → Cantor) (u : Quadrant (r + 2)) : Bool × Bool :=
  (marker (C.project u), code (forward (C.time u) x) (read (C.project u)))

theorem polygonCode_continuous {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) {code : (Quadrant r → Cantor) → Cantor}
    (hc : Continuous code) : Continuous (polygonCode C read marker code) := by
  apply continuous_pi
  intro u
  exact continuous_const.prodMk ((continuous_apply _).comp (hc.comp (forward_continuous _)))

theorem polygonCode_injective {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) {code : (Quadrant r → Cantor) → Cantor}
    (hc : Function.Injective code)
    (hr : ∀ g q, InfiniteRay q → ∀ (j lower : ℕ), ∃ n ≥ lower, read (g + n • q) = j) :
    Function.Injective (polygonCode C read marker code) := by
  intro x y h
  apply hc
  funext j
  let a := axisSite C.axis 1
  obtain ⟨n, _, hj⟩ := hr 0 (C.project a) (C.infiniteRay a C.axis_escape) j 0
  have he := congrArg Prod.snd (congrFun h (n • a))
  have step : read (C.project (n • a)) = j := by simpa only [C.project_nsmul, zero_add] using hj
  change code (forward (C.time (n • a)) x) (read (C.project (n • a))) =
    code (forward (C.time (n • a)) y) (read (C.project (n • a))) at he
  rw [step, C.axis_zero] at he
  simpa only [forward, add_zero] using he

theorem rayDepth {d : ℕ} {p : Quadrant d} (hp : ∀ i, 0 < p i)
    {k n : ℕ} (hk : k ≤ n) (a : Quadrant d) (i : Fin d) : k ≤ (a + n • p) i := by
  change k ≤ a i + n * p i
  exact hk.trans ((Nat.le_mul_of_pos_right _ (hp i)).trans (Nat.le_add_left _ _))

theorem polygonCode_commonFuture {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) {code : (Quadrant r → Cantor) → Cantor}
    (hc : Function.Injective code)
    (hr : ∀ g q, InfiniteRay q → ∀ (j lower : ℕ), ∃ n ≥ lower, read (g + n • q) = j)
    (hm : ∀ g q, InfiniteRay q → ∀ t, t ≠ 0 → ∀ lower : ℕ,
      ∃ n ≥ lower, marker (g + n • q) ≠ marker (g + n • q + t))
    (x y : Quadrant r → Cantor) :
    CommonFuture x y ↔ CommonFuture (polygonCode C read marker code x) (polygonCode C read marker code y) := by
  constructor
  · rintro ⟨a, b, eq⟩
    let v := natLattice a - natLattice b
    let A := positivePart (C.embed v)
    let B := positivePart (-C.embed v)
    have diff : natLattice A - natLattice B = C.embed v := positivePart_sub_negativePart _
    obtain ⟨m, hma, hmb⟩ : ∃ m : ℕ, (∀ i, a i ≤ m) ∧ (∀ i, b i ≤ m) := by
      let ma := Finset.univ.sup a
      let mb := Finset.univ.sup b
      exact ⟨max ma mb, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _),
        fun i => (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)⟩
    obtain ⟨n, hn⟩ := C.grows m
    let p : Quadrant (r + 2) := fun _ => n
    refine ⟨A + p, B + p, funext fun u => ?_⟩
    let s := u + (A + p)
    let t := u + (B + p)
    have hd : natLattice s - natLattice t = C.embed v := by
      dsimp [s, t]
      simp only [natLattice_add]
      rw [← diff]
      abel
    have pr : C.project s = C.project t := (C.project_eq_iff _ _).mpr ⟨v, hd.symm⟩
    have htime := C.translate s t v hd
    have hs (i : Fin r) : a i ≤ C.time s i := (hma i).trans (hn s (fun j => by
      change n ≤ u j + (A j + n)
      omega) i)
    have ht (i : Fin r) : b i ≤ C.time t i := (hmb i).trans (hn t (fun j => by
      change n ≤ u j + (B j + n)
      omega) i)
    let extra : Quadrant r := fun i => C.time s i - a i
    have ra : extra + a = C.time s := funext fun i => Nat.sub_add_cancel (hs i)
    have rb : extra + b = C.time t := by
      funext i
      have h := congrFun htime i
      change (C.time s i : ℤ) - (C.time t i : ℤ) = (a i : ℤ) - (b i : ℤ) at h
      change C.time s i - a i + b i = C.time t i
      have := hs i
      omega
    have labels : forward (C.time s) x = forward (C.time t) y := by
      rw [← ra, ← rb, ← forward_add_eq, ← forward_add_eq, eq]
    change polygonCode C read marker code x s = polygonCode C read marker code y t
    rw [polygonCode, polygonCode, pr, labels]
  · rintro ⟨a, b, eq⟩
    let p := axisSite C.axis 1
    have ray := C.infiniteRay p C.axis_escape
    have pr : C.project a = C.project b := by
      by_contra ne
      let t := C.project b - C.project a
      have hne : t ≠ 0 := sub_ne_zero.mpr fun he => ne he.symm
      obtain ⟨n, _, hn⟩ := hm (C.project a) (C.project p) ray t hne 0
      apply hn
      have h := congrArg Prod.fst (congrFun eq (n • p))
      change marker (C.project (n • p + a)) = marker (C.project (n • p + b)) at h
      rw [C.project_add, C.project_add, C.project_nsmul] at h
      calc
        _ = marker (n • C.project p + C.project a) := by rw [add_comm]
        _ = marker (n • C.project p + C.project b) := h
        _ = _ := congrArg marker (by dsimp [t]; abel)
    obtain ⟨sa, na, ha⟩ := C.axis_stable a
    obtain ⟨sb, nb, hb⟩ := C.axis_stable b
    refine ⟨sa, sb, hc ?_⟩
    funext j
    obtain ⟨n, hn, hj⟩ := hr (C.project a) (C.project p) ray j (max na nb)
    have h := congrArg Prod.snd (congrFun eq (n • p))
    change code (forward (C.time (n • p + a)) x) (read (C.project (n • p + a))) =
      code (forward (C.time (n • p + b)) y) (read (C.project (n • p + b))) at h
    rw [add_comm (n • p) a, add_comm (n • p) b, ha n ((le_max_left _ _).trans hn),
      hb n ((le_max_right _ _).trans hn), C.project_add, C.project_add, C.project_nsmul, ← pr, hj] at h
    exact h

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PolygonCode

-- BEGIN COMPLETE MODULE ComparisonProof.MarkerPack
section
                           
                             

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def markerHalf (m : ℕ) : ℕ := 2 * m + 1

def markerPeriod (m : ℕ) : ℕ := 2 * markerHalf m

def markerPayload {m : ℕ} (j : Fin m) : ℕ := markerHalf m + 1 + 2 * j.val

theorem markerPeriod_pos (m : ℕ) : 0 < markerPeriod m := by
  simp [markerPeriod, markerHalf]

theorem markerPayload_lt {m : ℕ} (j : Fin m) : markerPayload j < markerPeriod m := by
  have := j.isLt
  unfold markerPayload markerPeriod markerHalf
  omega

theorem markerPayload_injective (m : ℕ) : Function.Injective (@markerPayload m) := by
  intro i j h
  apply Fin.ext
  unfold markerPayload at h
  omega

/-- A run of ones, one mandatory zero, then isolated payload bits. -/
noncomputable def markerWord {m : ℕ} (word : Fin m → Bool) (r : ℕ) : Bool :=
  if r < markerHalf m then true
  else if h : ∃ j, r = markerPayload j then word (Classical.choose h)
  else false

theorem markerWord_ones {m : ℕ} (word : Fin m → Bool) {r : ℕ} (hr : r < markerHalf m) :
    markerWord word r = true := by
  simp [markerWord, hr]

theorem markerWord_separator {m : ℕ} (word : Fin m → Bool) :
    markerWord word (markerHalf m) = false := by
  have h : ¬ ∃ j : Fin m, markerHalf m = markerPayload j := by
    rintro ⟨j, hj⟩
    unfold markerPayload at hj
    omega
  simp [markerWord, h]

theorem markerWord_payload {m : ℕ} (word : Fin m → Bool) (j : Fin m) :
    markerWord word (markerPayload j) = word j := by
  have hnot : ¬ markerPayload j < markerHalf m := by
    unfold markerPayload
    omega
  have h : ∃ i : Fin m, markerPayload j = markerPayload i := ⟨j, rfl⟩
  rw [markerWord, if_neg hnot, dif_pos h]
  rw [← markerPayload_injective m (Classical.choose_spec h)]

theorem exists_phase_shift {P : ℕ} (hP : 0 < P) (a r : ℕ) (hr : r < P) :
    ∃ t : ℕ, t < P ∧ (t + a) % P = r := by
  let ar := a % P
  have ha : ar < P := Nat.mod_lt _ hP
  by_cases h : ar ≤ r
  · refine ⟨r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r - ar < P by omega)]
    change (r - ar + ar) % P = r
    rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hr]
  · refine ⟨P + r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show P + r - ar < P by omega)]
    change (P + r - ar + ar) % P = r
    have he : P + r - ar + ar = P + r := by omega
    rw [he, Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt hr]

private theorem marker_phase_separation_ordered (m a b : ℕ)
    (hab : a % markerPeriod m < b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  let P := markerPeriod m
  let L := markerHalf m
  let δ := b % P - a % P
  have hP : 0 < P := markerPeriod_pos m
  have eP : P = 2 * L := rfl
  have ha := Nat.mod_lt a hP
  have hb := Nat.mod_lt b hP
  have hδ : 0 < δ := Nat.sub_pos_of_lt hab
  have hδP : δ < P := lt_of_le_of_lt (Nat.sub_le ..) hb
  have eδ : a % P + δ = b % P := by
    dsimp [δ]
    omega
  have mod_translate (t : ℕ) : (t + b) % P = ((t + a) % P + δ) % P := by
    calc
      (t + b) % P = (t + b % P) % P := (Nat.add_mod_mod t b P).symm
      _ = (t + (a % P + δ)) % P := by rw [eδ]
      _ = (t + a + δ) % P := by rw [← add_assoc, Nat.add_mod_eq_add_mod_right δ (Nat.add_mod_mod t a P)]
      _ = ((t + a) % P + δ) % P := (Nat.mod_add_mod (t + a) P δ).symm
  by_cases hle : δ ≤ L
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a (L - δ) (by omega)
    refine ⟨t, ht, Or.inl ⟨by change (t + a) % P < L; rw [hta]; omega, ?_⟩⟩
    change (t + b) % P = L
    rw [mod_translate, hta, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a L (by omega)
    refine ⟨t, ht, Or.inr ⟨hta, ?_⟩⟩
    change (t + b) % P < L
    rw [mod_translate, hta, Nat.add_mod_eq_ite]
    rw [Nat.mod_eq_of_lt (show L < P by omega), Nat.mod_eq_of_lt hδP]
    rw [if_pos (show P ≤ L + δ by omega)]
    omega

/-- Different phases force opposite bits at some common offset. -/
theorem marker_phase_separation (m a b : ℕ) (hab : a % markerPeriod m ≠ b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact marker_phase_separation_ordered m a b h
  · obtain ⟨t, ht, hh⟩ := marker_phase_separation_ordered m b a h
    exact ⟨t, ht, hh.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩

def blockSite {d : ℕ} (axis : Fin d) (period : ℕ) (u : Quadrant d) (r : ℕ) : Quadrant d :=
  fun i => if i = axis then period * u i + r else u i

def blockBase {d : ℕ} (axis : Fin d) (period : ℕ) (a : Quadrant d) : Quadrant d :=
  fun i => if i = axis then a i / period else a i

theorem blockSite_axis {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r axis = P * u axis + r := by simp [blockSite]

theorem blockSite_other {d : ℕ} {axis i : Fin d} (hi : i ≠ axis) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r i = u i := by simp [blockSite, hi]

theorem blockSite_add {d : ℕ} (axis : Fin d) (P : ℕ) (u v : Quadrant d) (r s : ℕ) :
    blockSite axis P u r + blockSite axis P v s = blockSite axis P (u + v) (r + s) := by
  funext i
  change blockSite axis P u r i + blockSite axis P v s i = blockSite axis P (u + v) (r + s) i
  by_cases hi : i = axis
  · subst i
    simp only [blockSite_axis, Pi.add_apply, Nat.mul_add]
    omega
  · simp [blockSite, hi]

theorem blockBase_site {d : ℕ} (axis : Fin d) {P : ℕ} (hP : 0 < P)
    (u : Quadrant d) {r : ℕ} (hr : r < P) :
    blockBase axis P (blockSite axis P u r) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simp [blockBase, blockSite_axis, Nat.mul_add_div hP, Nat.div_eq_of_lt hr]
  · simp [blockBase, blockSite, hi]

theorem blockSite_decompose {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) :
    blockSite axis P (blockBase axis P u) (u axis % P) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simpa [blockSite_axis, blockBase, add_comm] using Nat.mod_add_div (u axis) P
  · simp [blockSite, blockBase, hi]

/-- Scale along one axis and pack a finite alphabet into binary markers. -/
noncomputable def markerPack {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d) : Bool :=
  markerWord (code (x (blockBase axis (markerPeriod m) u))) (u axis % markerPeriod m)

theorem markerPack_site {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d)
    {r : ℕ} (hr : r < markerPeriod m) :
    markerPack axis code x (blockSite axis (markerPeriod m) u r) = markerWord (code (x u)) r := by
  simp only [markerPack, blockSite_axis, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    blockBase_site axis (markerPeriod_pos m) u hr]

theorem markerPack_continuous {d m : ℕ} {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (axis : Fin d) (code : A → Fin m → Bool) : Continuous (markerPack axis code) :=
  continuous_pi fun u => (continuous_of_discreteTopology
    (f := fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (continuous_apply _)

theorem markerPack_measurable {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) (code : A → Fin m → Bool) :
    Measurable (markerPack axis code) :=
  measurable_pi_lambda _ fun u => (measurable_of_countable
    (fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (measurable_pi_apply _)

theorem markerPack_injective {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) :
    Function.Injective (markerPack axis code) := by
  intro x y h
  funext u
  apply hcode
  funext j
  have h' := congrFun h (blockSite axis (markerPeriod m) u (markerPayload j))
  simpa only [markerPack_site _ _ _ _ (markerPayload_lt j), markerWord_payload] using h'

theorem markerPack_forward {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    (x : Quadrant d → A) (a : Quadrant d) :
    forward (blockSite axis (markerPeriod m) a 0) (markerPack axis code x) =
      markerPack axis code (forward a x) := by
  funext u
  let P := markerPeriod m
  have hr := Nat.mod_lt (u axis) (markerPeriod_pos m)
  let b := blockBase axis P u
  let r := u axis % P
  have h : blockSite axis P b r = u := blockSite_decompose axis P u
  calc
    forward (blockSite axis P a 0) (markerPack axis code x) u =
      markerPack axis code x (blockSite axis P (b + a) r) := by
        change markerPack axis code x (u + blockSite axis P a 0) = _
        rw [← h, blockSite_add, add_zero]
    _ = markerWord (code (x (b + a))) r := markerPack_site axis code x (b + a) hr
    _ = markerPack axis code (forward a x) u := by
      exact (markerPack_site axis code (forward a x) b hr).symm.trans (congrArg _ h)

theorem markerPack_equal_phase {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    {x y : Quadrant d → A} {a b : Quadrant d}
    (h : forward a (markerPack axis code x) = forward b (markerPack axis code y)) :
    a axis % markerPeriod m = b axis % markerPeriod m := by
  classical
  by_contra hne
  obtain ⟨t, _, hphase⟩ := marker_phase_separation m (a axis) (b axis) hne
  let v : Quadrant d := fun i => if i = axis then t else 0
  have he := congrFun h v
  change markerPack axis code x (v + a) = markerPack axis code y (v + b) at he
  have ha : (v + a) axis = t + a axis := by simp [v]
  have hb : (v + b) axis = t + b axis := by simp [v]
  unfold markerPack at he
  rw [ha, hb] at he
  rcases hphase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [markerWord_ones _ h1, h2, markerWord_separator] at he
    contradiction
  · rw [h1, markerWord_separator, markerWord_ones _ h2] at he
    contradiction

theorem markerPack_commonFuture_iff {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) (x y : Quadrant d → A) :
    CommonFuture (markerPack axis code x) (markerPack axis code y) ↔ CommonFuture x y := by
  classical
  constructor
  · rintro ⟨a, b, h⟩
    have same := markerPack_equal_phase axis code h
    let P := markerPeriod m
    obtain ⟨t, _, ht⟩ := exists_phase_shift (markerPeriod_pos m) (a axis) 0 (markerPeriod_pos m)
    let v : Quadrant d := fun i => if i = axis then t else 0
    have av : (a + v) axis % P = 0 := by simpa [v, add_comm] using ht
    have bv : (b + v) axis % P = 0 := by
      exact (Nat.add_mod_eq_add_mod_right (v axis) same.symm).trans av
    have hp := commonFuture_pad h v
    have ea := blockSite_decompose axis P (a + v)
    have eb := blockSite_decompose axis P (b + v)
    rw [av] at ea
    rw [bv] at eb
    rw [← ea, ← eb, markerPack_forward, markerPack_forward] at hp
    exact ⟨blockBase axis P (a + v), blockBase axis P (b + v), markerPack_injective axis hcode hp⟩
  · rintro ⟨a, b, h⟩
    exact ⟨blockSite axis (markerPeriod m) a 0, blockSite axis (markerPeriod m) b 0,
      by rw [markerPack_forward, markerPack_forward, h]⟩

theorem markerPack_reduces {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) {code : A → Fin m → Bool}
    (hcode : Function.Injective code) :
    BorelReducible (ShiftRel d A) (ShiftRel d Bool) :=
  ⟨markerPack axis code, markerPack_measurable axis code,
    fun x y => (markerPack_commonFuture_iff axis hcode x y).symm⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.MarkerPack

-- BEGIN COMPLETE MODULE ComparisonProof.MarkerResidual
section
                                 
                                    

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def scaleNormal {d : ℕ} (axis : Fin d) (P : ℕ) (L : Fin d → ℤ) : Fin d → ℤ :=
  fun i => if i = axis then L i * (P : ℤ) else L i

theorem scaleNormal_twoSided {d : ℕ} (axis : Fin d) {P : ℕ} (hP : 0 < P)
    {L : Fin d → ℤ} (hL : TwoSidedNormal L) : TwoSidedNormal (scaleNormal axis P L) := by
  have hP' : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hL
  refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · by_cases h : i = axis
    · simpa [scaleNormal, h] using mul_pos hi hP'
    · simpa [scaleNormal, h] using hi
  · by_cases h : j = axis
    · simpa [scaleNormal, h] using mul_neg_of_neg_of_pos hj hP'
    · simpa [scaleNormal, h] using hj

theorem normalValue_blockSite {d : ℕ} (axis : Fin d) (P : ℕ) (L : Fin d → ℤ)
    (u : Quadrant d) (r : ℕ) :
    NormalValue L (natLattice (blockSite axis P u r)) =
      NormalValue (scaleNormal axis P L) (natLattice u) + L axis * (r : ℤ) := by
  classical
  unfold NormalValue
  have mark : (∑ i : Fin d, if i = axis then L axis * (r : ℤ) else 0) =
      L axis * (r : ℤ) := by simp
  rw [← mark, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = axis
  · subst i
    simp [blockSite, scaleNormal, natLattice, Nat.cast_add, Nat.cast_mul]
    ring
  · simp [blockSite, scaleNormal, natLattice, hi]

private theorem markerPack_detects_incompatible {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A)
    {L h : Fin d → ℤ} (hL : TwoSidedNormal L)
    (hphase : (positivePart h) axis % markerPeriod m ≠ (positivePart (-h)) axis % markerPeriod m) :
    HasCofinalLevelDisagreements (markerPack axis code x) L h := by
  classical
  let P := markerPeriod m
  let a := positivePart h
  let b := positivePart (-h)
  obtain ⟨t, _, phase⟩ := marker_phase_separation m (a axis) (b axis) hphase
  obtain ⟨p, hp, hlevel⟩ := twoSidedNormal_positive_ray hL
  let start : Quadrant d := fun i => if i = axis then t else 0
  refine ⟨NormalValue L (natLattice start), ?_⟩
  intro n
  let u : Quadrant d := start + fun i => (n * P) * p i
  have hstep (i : Fin d) : n ≤ (n * P) * p i := by
    have first : n ≤ n * P := Nat.le_mul_of_pos_right n (markerPeriod_pos m)
    exact first.trans (Nat.le_mul_of_pos_right _ (hp i))
  refine ⟨u, fun i => ?_, ?_, ?_⟩
  · change n ≤ start i + (n * P) * p i
    exact (hstep i).trans (Nat.le_add_left _ _)
  · change NormalValue L (natLattice u) = _
    unfold u
    rw [natLattice_add, normalValue_add]
    have he : natLattice (d := d) (fun i => (n * P) * p i) =
        fun i => ((n * P : ℕ) : ℤ) * natLattice p i := by
      funext i
      simp [natLattice]
    rw [he, normalValue_mul, hlevel, mul_zero, add_zero]
  · change markerPack axis code x (u + a) ≠ markerPack axis code x (u + b)
    have eq (z : Quadrant d) : (u + z) axis % P = (t + z axis) % P := by
      have e : (u + z) axis = P * (n * p axis) + (t + z axis) := by
        simp [u, start]
        ring
      rw [e, Nat.mul_add_mod]
    unfold markerPack
    rw [eq a, eq b]
    rcases phase with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [markerWord_ones _ ha, hb, markerWord_separator]
      decide
    · rw [ha, markerWord_separator, markerWord_ones _ hb]
      decide

private theorem parts_at_most_one {d : ℕ} (h : Fin d → ℤ) (i : Fin d) :
    positivePart h i = 0 ∨ positivePart (-h) i = 0 := by
  change (h i).toNat = 0 ∨ (-h i).toNat = 0
  omega

private theorem markerPack_detects_compatible {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code)
    {x : Quadrant d → A} (hx : HasStrongResidualDisagreements x)
    {L h : Fin d → ℤ} (hL : TwoSidedNormal L) (hh : h ≠ 0)
    (same : (positivePart h) axis % markerPeriod m = (positivePart (-h)) axis % markerPeriod m) :
    HasCofinalLevelDisagreements (markerPack axis code x) L h := by
  classical
  let P := markerPeriod m
  let pa := positivePart h
  let pb := positivePart (-h)
  let a := blockBase axis P pa
  let b := blockBase axis P pb
  have same0 : pa axis % P = 0 ∧ pb axis % P = 0 := by
    rcases parts_at_most_one h axis with ha | hb
    · have he : pa axis % P = 0 := by simp [pa, ha]
      exact ⟨he, same.symm.trans he⟩
    · have he : pb axis % P = 0 := by simp [pb, hb]
      exact ⟨same.trans he, he⟩
  have ea : blockSite axis P a 0 = pa := by
    simpa only [same0.1] using blockSite_decompose axis P pa
  have eb : blockSite axis P b 0 = pb := by
    simpa only [same0.2] using blockSite_decompose axis P pb
  have nab : a ≠ b := by
    intro he
    have eq := ea.symm.trans (congrArg (fun z => blockSite axis P z 0) he) |>.trans eb
    apply hh
    rw [← positivePart_sub_negativePart h]
    change natLattice pa - natLattice pb = 0
    rw [eq, sub_self]
  let h' := cropDifference a b
  have hpart (i : Fin d) : a i = 0 ∨ b i = 0 := by
    rcases parts_at_most_one h i with ha | hb
    · exact Or.inl (by simp [a, blockBase, pa, ha])
    · exact Or.inr (by simp [b, blockBase, pb, hb])
  have ha' : positivePart h' = a := by
    funext i
    change ((a i : ℤ) - (b i : ℤ)).toNat = a i
    rcases hpart i with ha | hb <;> omega
  have hb' : positivePart (-h') = b := by
    funext i
    change (-((a i : ℤ) - (b i : ℤ))).toNat = b i
    rcases hpart i with ha | hb <;> omega
  obtain ⟨z, hz⟩ := hx (scaleNormal axis P L)
    (scaleNormal_twoSided axis (markerPeriod_pos m) hL) h' (cropDifference_ne_zero nab)
  let good (j : Fin m) (v : Quadrant d) : Prop :=
    NormalValue (scaleNormal axis P L) (natLattice v) = z ∧
      code (x (v + a)) j ≠ code (x (v + b)) j
  have hg : IsCofinal fun v => ∃ j, good j v := by
    intro n
    obtain ⟨v, hv, level, hd⟩ := hz n
    refine ⟨v, hv, ?_⟩
    change x (v + positivePart h') ≠ x (v + positivePart (-h')) at hd
    rw [ha', hb'] at hd
    have bit : ∃ j, code (x (v + a)) j ≠ code (x (v + b)) j := by
      by_contra! h
      exact hd (hcode (funext h))
    obtain ⟨j, hj⟩ := bit
    exact ⟨j, level, hj⟩
  obtain ⟨j, hj⟩ := cofinal_finite_disjunction hg
  refine ⟨z + L axis * (markerPayload j : ℤ), ?_⟩
  intro n
  obtain ⟨v, hv, lvl, bit⟩ := hj n
  refine ⟨blockSite axis P v (markerPayload j), fun i => ?_, ?_, ?_⟩
  · by_cases hi : i = axis
    · subst i
      rw [blockSite_axis]
      exact (hv axis).trans ((Nat.le_mul_of_pos_left _ (markerPeriod_pos m)).trans
        (Nat.le_add_right _ _))
    · simpa [blockSite, hi] using hv i
  · change NormalValue L (natLattice (blockSite axis P v (markerPayload j))) = _
    rw [normalValue_blockSite, lvl]
  · change markerPack axis code x (blockSite axis P v (markerPayload j) + pa) ≠
      markerPack axis code x (blockSite axis P v (markerPayload j) + pb)
    rw [← ea, ← eb, blockSite_add, blockSite_add, add_zero]
    rw [markerPack_site _ _ _ _ (markerPayload_lt j), markerPack_site _ _ _ _ (markerPayload_lt j),
      markerWord_payload, markerWord_payload]
    exact bit

theorem markerPack_preserves_strongResidual {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) {x : Quadrant d → A}
    (hx : HasStrongResidualDisagreements x) :
    HasStrongResidualDisagreements (markerPack axis code x) := by
  intro L hL h hh
  by_cases hphase :
      (positivePart h) axis % markerPeriod m = (positivePart (-h)) axis % markerPeriod m
  · exact markerPack_detects_compatible axis hcode hx hL hh hphase
  · exact markerPack_detects_incompatible axis code x hL hphase

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.MarkerResidual

-- BEGIN COMPLETE MODULE ComparisonProof.PolygonResidual
section
                                  
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem normalValue_rayZero {D : ℕ} (L : Fin D → ℤ) {p : Quadrant D}
    (hp : NormalValue L (natLattice p) = 0) (n : ℕ) :
    NormalValue L (natLattice (n • p)) = 0 := by
  rw [natLattice_nsmul]
  change NormalValue L (fun i => n • natLattice p i) = 0
  simp only [nsmul_eq_mul, normalValue_mul, hp, mul_zero]

theorem polygonCode_strongResidual {r : ℕ} (C : PolygonClock r) (read : PolygonGroup C → ℕ)
    (marker : PolygonGroup C → Bool) {code : (Quadrant r → Cantor) → Cantor}
    (hc : Function.Injective code)
    (hr : ∀ g q, InfiniteRay q → ∀ (j lower : ℕ), ∃ n ≥ lower, read (g + n • q) = j)
    (hm : ∀ g q, InfiniteRay q → ∀ t, t ≠ 0 → ∀ lower : ℕ,
      ∃ n ≥ lower, marker (g + n • q) ≠ marker (g + n • q + t))
    (x : FreeArray r Cantor) : HasStrongResidualDisagreements (polygonCode C read marker code x.val) := by
  intro L hL h hh
  obtain ⟨p, hp, hp0, hesc⟩ := C.positive_escape L hL
  let a := positivePart h
  let b := positivePart (-h)
  have diff : natLattice a - natLattice b = h := positivePart_sub_negativePart h
  refine ⟨0, fun N => ?_⟩
  by_cases pr : C.project a = C.project b
  · obtain ⟨v, hv⟩ := (C.project_eq_iff _ _).mp pr
    have hv' : C.embed v = h := hv.trans diff
    have hnz : v ≠ 0 := by
      rintro rfl
      exact hh (hv'.symm.trans C.embed.map_zero)
    obtain ⟨w, hw0, hwesc, hwstable⟩ := C.level_stable L hL
    let u := N • p
    obtain ⟨s, ns, hs⟩ := hwstable (u + a)
    obtain ⟨t, nt, ht⟩ := hwstable (u + b)
    let bound := max ns nt
    have hd (k : ℕ) : natLattice (u + a + k • w) - natLattice (u + b + k • w) = C.embed v := by
      rw [hv]
      simp only [natLattice_add]
      abel
    have hst : natLattice s - natLattice t = v := by
      have he := C.translate _ _ v (hd bound)
      rw [hs bound (le_max_left _ _), ht bound (le_max_right _ _)] at he
      exact he
    have hdiff : s ≠ t := fun eq => hnz (by simpa only [eq, sub_self] using hst.symm)
    have ne : code (forward s x.val) ≠ code (forward t x.val) := fun eq => hdiff (x.property (hc eq))
    obtain ⟨j, hj⟩ : ∃ j, code (forward s x.val) j ≠ code (forward t x.val) j := by
      by_contra! eq
      exact ne (funext eq)
    obtain ⟨k, hk, hread⟩ := hr (C.project (u + a)) (C.project w) (C.infiniteRay _ hwesc) j bound
    refine ⟨u + k • w, fun i => ?_, ?_, ?_⟩
    · have h := rayDepth hp (le_refl N) (0 : Quadrant (r + 2)) i
      have hu : N ≤ u i := by simpa only [zero_add] using h
      exact hu.trans (Nat.le_add_right _ _)
    · change NormalValue L (natLattice (u + k • w)) = 0
      rw [natLattice_add, normalValue_add, normalValue_rayZero L hp0, normalValue_rayZero L hw0, add_zero]
    · change polygonCode C read marker code x.val (u + k • w + a) ≠
        polygonCode C read marker code x.val (u + k • w + b)
      intro eq
      have he := congrArg Prod.snd eq
      rw [show u + k • w + a = u + a + k • w by abel,
        show u + k • w + b = u + b + k • w by abel] at he
      simp only [polygonCode, hs k ((le_max_left _ _).trans hk), ht k ((le_max_right _ _).trans hk),
        C.project_add, C.project_nsmul, ← pr] at he
      simp only [C.project_add] at hread
      exact hj (by rwa [hread] at he)
  · let δ := C.project b - C.project a
    have hδ : δ ≠ 0 := sub_ne_zero.mpr fun he => pr he.symm
    obtain ⟨n, hn, hmarker⟩ := hm (C.project a) (C.project p) (C.infiniteRay _ hesc) δ hδ N
    refine ⟨n • p, fun i => ?_, normalValue_rayZero L hp0 n, ?_⟩
    · simpa only [zero_add] using rayDepth hp hn (0 : Quadrant (r + 2)) i
    · change polygonCode C read marker code x.val (n • p + a) ≠
        polygonCode C read marker code x.val (n • p + b)
      intro eq
      have he := congrArg Prod.fst eq
      change marker (C.project (n • p + a)) = marker (C.project (n • p + b)) at he
      rw [C.project_add, C.project_add, C.project_nsmul] at he
      apply hmarker
      calc
        _ = marker (n • C.project p + C.project a) := by rw [add_comm]
        _ = marker (n • C.project p + C.project b) := he
        _ = _ := congrArg marker (by dsimp [δ]; abel)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PolygonResidual

-- BEGIN COMPLETE MODULE ComparisonProof.TwoTracks
section
                                 
                                 
                               
                              

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A binary word that separates any two shifted tracks arbitrarily far along every
positive arithmetic progression. -/
def SeparatingWord (word : ℕ → Bool) : Prop :=
  ∀ a b step : ℕ, a ≠ b → 0 < step → ∀ lower : ℕ,
    ∃ n ≥ lower, word (a + n * step) ≠ word (b + n * step)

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

theorem exists_separatingWord : ∃ word : ℕ → Bool, SeparatingWord word := by
  let indices (q : WordRequest) (n : ℕ) (i : Fin 2) :=
    (if i = 0 then q.a else q.b) + n * q.step
  let labels (_ : WordRequest) (i : Fin 2) : Bool := decide (i = 0)
  have hslots (q : WordRequest) (n : ℕ) : Function.Injective (indices q n) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · simp [indices] at h
      exact (q.different h).elim
    · simp [indices] at h
      exact (q.different h.symm).elim
    · rfl
  have hray (q : WordRequest) (i : Fin 2) : Function.Injective (fun n => indices q n i) := by
    intro n m h
    change (if i = 0 then q.a else q.b) + n * q.step =
      (if i = 0 then q.a else q.b) + m * q.step at h
    exact (Nat.mul_right_cancel q.positive (Nat.add_left_cancel h))
  obtain ⟨word, hword⟩ := exists_table_of_fresh_requests indices labels hslots hray
  refine ⟨word, ?_⟩
  intro a b step hab hs lower
  let q : WordRequest := ⟨a, b, step, hab, hs⟩
  obtain ⟨n, hn, h⟩ := hword q lower
  refine ⟨n, hn, ?_⟩
  have ha : word (a + n * step) = true := by simpa [q, indices, labels] using h 0
  have hb : word (b + n * step) = false := by simpa [q, indices, labels] using h 1
  rw [ha, hb]
  decide

def frontSite {d : ℕ} (u : Quadrant (d + 1)) : Quadrant d :=
  fun i => u i.castSucc

def lastSite {d : ℕ} (u : Quadrant (d + 1)) : ℕ :=
  u (Fin.last d)

def joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) : Quadrant (d + 1) :=
  Fin.snoc u n

@[simp] theorem frontSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    frontSite (joinSite u n) = u := by
  funext i
  simp [frontSite, joinSite]

@[simp] theorem lastSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    lastSite (joinSite u n) = n := by
  simp [lastSite, joinSite]

@[simp] theorem frontSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    frontSite (u + v) = frontSite u + frontSite v := rfl

@[simp] theorem lastSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    lastSite (u + v) = lastSite u + lastSite v := rfl

def bitSchedule (t : ℕ) : ℕ := (Nat.unpair t).1

theorem bitSchedule_unbounded (j bound : ℕ) : ∃ t ≥ bound, bitSchedule t = j := by
  refine ⟨Nat.pair j bound, ?_, ?_⟩
  · simpa using Nat.unpair_right_le (Nat.pair j bound)
  · simp [bitSchedule, Nat.unpair_pair]

def cantorTwoTracks {d : ℕ} (word : ℕ → Bool) (x : Quadrant d → Cantor)
    (u : Quadrant (d + 1)) : Bool × Bool :=
  (x (frontSite u) (bitSchedule (lastSite u)), word (lastSite u))

theorem cantorTwoTracks_continuous {d : ℕ} (word : ℕ → Bool) :
    Continuous (cantorTwoTracks (d := d) word) :=
  continuous_pi fun u => ((continuous_apply (bitSchedule (lastSite u))).comp
    (continuous_apply (frontSite u))).prodMk continuous_const

theorem cantorTwoTracks_recovers_crops {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) {x y : Quadrant d → Cantor} {a b : Quadrant (d + 1)}
    (h : forward a (cantorTwoTracks word x) = forward b (cantorTwoTracks word y)) :
    lastSite a = lastSite b ∧ forward (frontSite a) x = forward (frontSite b) y := by
  have lastSame : lastSite a = lastSite b := by
    by_contra hn
    obtain ⟨n, _, nh⟩ := hw _ _ 1 hn (by simp) 0
    have e := congrArg Prod.snd (congrFun h (joinSite 0 n))
    apply nh
    simpa [forward, cantorTwoTracks, Nat.add_comm] using e
  refine ⟨lastSame, ?_⟩
  funext u j
  obtain ⟨t, ht, hj⟩ := bitSchedule_unbounded j (lastSite a)
  have ha : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
  have hb : t - lastSite a + lastSite b = t := by simpa [lastSame] using ha
  have e := congrArg Prod.fst (congrFun h (joinSite u (t - lastSite a)))
  simpa only [forward, cantorTwoTracks, frontSite_add, lastSite_add,
    frontSite_joinSite, lastSite_joinSite, ha, hb, hj] using e

theorem cantorTwoTracks_commonFuture_iff {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) (x y : Quadrant d → Cantor) :
    CommonFuture (cantorTwoTracks word x) (cantorTwoTracks word y) ↔ CommonFuture x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨frontSite a, frontSite b, (cantorTwoTracks_recovers_crops hw h).2⟩
  · rintro ⟨a, b, h⟩
    refine ⟨joinSite a 0, joinSite b 0, ?_⟩
    funext u
    change cantorTwoTracks word x (u + joinSite a 0) = cantorTwoTracks word y (u + joinSite b 0)
    simp only [cantorTwoTracks, frontSite_add, frontSite_joinSite, lastSite_add, lastSite_joinSite,
      Nat.add_zero, Prod.mk.injEq, and_true]
    exact congrFun (congrFun h (frontSite u)) (bitSchedule (lastSite u))

def twoBitCode (pair : Bool × Bool) (i : Fin 2) : Bool :=
  if i = 0 then pair.1 else pair.2

theorem twoBitCode_injective : Function.Injective twoBitCode := by
  intro x y h
  exact Prod.ext (by simpa [twoBitCode] using congrFun h (0 : Fin 2))
    (by simpa [twoBitCode] using congrFun h (1 : Fin 2))

theorem cantorShift_to_successorBinary (d : ℕ) :
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) := by
  obtain ⟨word, hw⟩ := exists_separatingWord
  have track : BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) (Bool × Bool)) :=
    ⟨cantorTwoTracks word, (cantorTwoTracks_continuous word).measurable,
      fun x y => (cantorTwoTracks_commonFuture_iff hw x y).symm⟩
  exact track.trans (markerPack_reduces (Fin.last d) twoBitCode_injective)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.TwoTracks

-- BEGIN COMPLETE MODULE ComparisonProof.VerticalLevels
section
                                      
                                

set_option autoImplicit false
open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def frontNormal {d : ℕ} (L : Fin (d + 1) → ℤ) : Fin d → ℤ := fun i => L i.castSucc

theorem normalValue_joinSite {d : ℕ} (L : Fin (d + 1) → ℤ) (u : Quadrant d) (t : ℕ) :
    NormalValue L (natLattice (joinSite u t)) =
      NormalValue (frontNormal L) (natLattice u) + L (Fin.last d) * (t : ℤ) := by
  rw [NormalValue, Fin.sum_univ_castSucc, NormalValue]
  simp [frontNormal, natLattice, joinSite]

theorem frontNormal_twoSided {d : ℕ} {L : Fin (d + 1) → ℤ}
    (hL : TwoSidedNormal L) (h0 : L (Fin.last d) = 0) : TwoSidedNormal (frontNormal L) := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := hL
  refine ⟨?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => omega
    | cast i => exact ⟨i, hi⟩
  · induction j using Fin.lastCases with
    | last => omega
    | cast j => exact ⟨j, hj⟩

theorem exists_tiltedNormal {d : ℕ} (hd : 2 ≤ d) {L : Fin (d + 1) → ℤ}
    (hL : TwoSidedNormal L) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hc : 0 < s * L (Fin.last d)) :
    ∃ G : Fin d → ℤ, (∀ i, 0 < G i) ∧
      TwoSidedNormal (fun i => (2 * s) * frontNormal L i + G i) := by
  classical
  have hneg : ∃ i, s * frontNormal L i < 0 := by
    obtain e | e := hs
    · obtain ⟨i, hi⟩ := hL.2
      induction i using Fin.lastCases with
      | last => simpa [e] using (not_lt_of_ge (le_of_lt hc) (by simpa [e] using hi) : False)
      | cast i => exact ⟨i, by simpa [frontNormal, e] using hi⟩
    · obtain ⟨i, hi⟩ := hL.1
      induction i using Fin.lastCases with
      | last => simp only [e, neg_mul, one_mul] at hc; omega
      | cast i => exact ⟨i, by simpa [frontNormal, e] using hi⟩
  obtain ⟨i, hi⟩ := hneg
  letI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, hj⟩ := exists_ne i
  let G (k : Fin d) : ℤ := if k = j then |(2 * s) * frontNormal L k| + 1 else 1
  refine ⟨G, fun k => ?_, ⟨⟨j, ?_⟩, i, ?_⟩⟩
  · by_cases h : k = j
    · have hnonneg := abs_nonneg ((2 * s) * frontNormal L k)
      simp only [G, if_pos h]
      omega
    · simp [G, h]
  · have hle := neg_le_abs ((2 * s) * frontNormal L j)
    simp only [G, if_pos rfl]
    omega
  · have he : (2 * s) * frontNormal L i = 2 * (s * frontNormal L i) := by ring
    simp only [G, if_neg hj.symm, he]
    omega

theorem tiltedLevel_lifts {d : ℕ} (hd : 2 ≤ d) {x : Quadrant d → Bool}
    (hx : HasStrongResidualDisagreements x) (L : Fin (d + 1) → ℤ) (hL : TwoSidedNormal L)
    (v : Fin d → ℤ) (hv : v ≠ 0) :
    ∃ m : ℤ, IsCofinal (fun u : Quadrant (d + 1) =>
      NormalValue L (natLattice u) = m ∧ Disagrees x v (frontSite u)) := by
  classical
  let c := L (Fin.last d)
  by_cases hc : c = 0
  · obtain ⟨m, hm⟩ := hx (frontNormal L) (frontNormal_twoSided hL hc) v hv
    refine ⟨m, fun N => ?_⟩
    obtain ⟨u, hu, hlevel, hdis⟩ := hm N
    refine ⟨joinSite u N, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simp [joinSite]
      | cast i => simpa [joinSite] using hu i
    · rw [normalValue_joinSite, show L (Fin.last d) = 0 from hc, zero_mul, add_zero]
      exact hlevel
    · simpa only [frontSite_joinSite] using hdis
  let s : ℤ := if 0 < c then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split <;> simp
  have hsc : 0 < s * c := by
    dsimp [s]
    split <;> simp_all <;> omega
  let q := (2 * s) * c
  have hq : 0 < q := by dsimp [q]; rw [mul_assoc]; omega
  obtain ⟨G, hG, hmix⟩ := exists_tiltedNormal hd hL hs hsc
  let M : Fin d → ℤ := fun i => (2 * s) * frontNormal L i + G i
  obtain ⟨m, hm⟩ := hx M hmix v hv
  have grow (N : ℕ) (u : Quadrant d) (hu : ∀ i, N ≤ u i) :
      (N : ℤ) ≤ NormalValue G (natLattice u) := by
    let i : Fin d := ⟨0, by omega⟩
    have hi : (N : ℤ) ≤ (u i : ℤ) := by exact_mod_cast hu i
    have hmul : (u i : ℤ) ≤ G i * (u i : ℤ) := by nlinarith [hG i, Int.natCast_nonneg (u i)]
    exact hi.trans (hmul.trans (Finset.single_le_sum (fun j _ =>
      mul_nonneg (le_of_lt (hG j)) (Int.natCast_nonneg _)) (Finset.mem_univ i)))
  let good (b : Fin q.toNat) (u : Quadrant d) :=
    NormalValue M (natLattice u) = m ∧ Disagrees x v u ∧ NormalValue G (natLattice u) % q = b.val
  have hgood : IsCofinal (fun u => ∃ b, good b u) := by
    intro N
    obtain ⟨u, hu, hl, he⟩ := hm N
    let z := NormalValue G (natLattice u) % q
    have hz0 : 0 ≤ z := Int.emod_nonneg _ (ne_of_gt hq)
    have hzq : z < q := Int.emod_lt_of_pos _ hq
    let b : Fin q.toNat := ⟨z.toNat, by omega⟩
    exact ⟨u, hu, b, hl, he, (Int.toNat_of_nonneg hz0).symm⟩
  obtain ⟨b, hb⟩ := cofinal_finite_disjunction hgood
  let k : ℤ := (m - b.val) / (2 * s)
  refine ⟨k, fun N => ?_⟩
  obtain ⟨u, hu, hl, hdis, hr⟩ := hb (N * q.toNat)
  let z := NormalValue G (natLattice u)
  let t := (z / q).toNat
  have hz : (N : ℤ) * q ≤ z := by
    have h := grow (N * q.toNat) u hu
    simpa [Int.natCast_mul, Int.toNat_of_nonneg (le_of_lt hq)] using h
  have ht : N ≤ t := by
    have h := (Int.le_ediv_iff_mul_le hq).mpr hz
    omega
  have hu' (i : Fin d) : N ≤ u i :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (hu i)
  refine ⟨joinSite u t, ?_, ?_, by simpa only [frontSite_joinSite] using hdis⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [joinSite] using ht
    | cast i => simpa [joinSite] using hu' i
  · have hz0 : 0 ≤ z / q := Int.ediv_nonneg (by nlinarith [Int.natCast_nonneg N]) (le_of_lt hq)
    have htz : (t : ℤ) = z / q := Int.toNat_of_nonneg hz0
    have hdiv : q * (t : ℤ) + b.val = z := by
      rw [htz, ← hr]
      exact Int.ediv_add_emod z q
    have hsum : (2 * s) * NormalValue (frontNormal L) (natLattice u) + z = m := by
      rw [← hl]
      simp only [NormalValue, M, add_mul, Finset.sum_add_distrib, Finset.mul_sum, z]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [normalValue_joinSite]
    change NormalValue (frontNormal L) (natLattice u) + c * (t : ℤ) = k
    have e : (NormalValue (frontNormal L) (natLattice u) + c * (t : ℤ)) * (2 * s) = m - b.val := by
      calc
        _ = (2 * s) * NormalValue (frontNormal L) (natLattice u) + q * (t : ℤ) := by dsimp [q]; ring
        _ = _ := by omega
    dsimp [k]
    rw [← e, Int.mul_ediv_cancel _ (by rcases hs with he | he <;> simp [he])]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.VerticalLevels

-- BEGIN COMPLETE MODULE ComparisonProof.OrbitLimits
section
                                    
                                           
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def tailOrbitSites {d : ℕ} {A : Type*} (x : Quadrant d → A) (n : ℕ) : Set (Quadrant d → A) :=
  {y | ∃ u : Quadrant d, (∀ i, n ≤ u i) ∧ forward u x = y}

theorem tailOrbitSites_antitone {d : ℕ} {A : Type*} (x : Quadrant d → A) :
    Antitone (tailOrbitSites x) := by
  intro a b hab y hy
  obtain ⟨u, hu, e⟩ := hy
  exact ⟨u, fun i => hab.trans (hu i), e⟩

theorem tailOrbitSites_nonempty {d : ℕ} {A : Type*} (x : Quadrant d → A) (n : ℕ) :
    (tailOrbitSites x n).Nonempty :=
  ⟨forward (fun _ => n) x, fun _ => n, fun _ => le_rfl, rfl⟩

theorem tailOrbitLimit_closed {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) : IsClosed (tailOrbitLimit x) :=
  isClosed_iInter fun _ => isClosed_closure

theorem tailOrbitLimit_nonempty {d : ℕ} {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (x : Quadrant d → A) : (tailOrbitLimit x).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closure (tailOrbitSites x n))
    (fun n => closure_mono (tailOrbitSites_antitone x (Nat.le_succ n)))
    (fun n => (tailOrbitSites_nonempty x n).mono subset_closure)
    isClosed_closure.isCompact (fun _ => isClosed_closure)

theorem forward_swap {d : ℕ} {A : Type*} (a b : Quadrant d) (x : Quadrant d → A) :
    forward a (forward b x) = forward b (forward a x) := by
  rw [forward_add_eq, forward_add_eq, add_comm a b]

theorem tailOrbitSites_forward_image {d : ℕ} {A : Type*} (x : Quadrant d → A)
    (a : Quadrant d) (n : ℕ) :
    forward a '' tailOrbitSites x n = tailOrbitSites (forward a x) n := by
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, forward_swap u a x⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨forward u x, ⟨u, hu, rfl⟩, forward_swap a u x⟩

theorem tailOrbitLimit_forward_eq {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) (a : Quadrant d) : tailOrbitLimit (forward a x) = tailOrbitLimit x := by
  classical
  ext z
  change z ∈ ⋂ n, closure (tailOrbitSites (forward a x) n) ↔
    z ∈ ⋂ n, closure (tailOrbitSites x n)
  simp only [Set.mem_iInter]
  constructor
  · intro hz n
    exact closure_mono (show tailOrbitSites (forward a x) n ⊆ tailOrbitSites x n from by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v + a, fun i => (hv i).trans (Nat.le_add_right (v i) (a i)),
        (forward_add_eq v a x).symm⟩) (hz n)
  · intro hz n
    let m := Finset.univ.sup a
    exact closure_mono (show tailOrbitSites x (n + m) ⊆ tailOrbitSites (forward a x) n from by
      rintro _ ⟨v, hv, rfl⟩
      have ha (i : Fin d) : a i ≤ m := Finset.le_sup (f := a) (Finset.mem_univ i)
      have hpoint (i : Fin d) : n + a i ≤ v i := (Nat.add_le_add_left (ha i) n).trans (hv i)
      let u : Quadrant d := fun i => v i - a i
      have heq : u + a = v := funext fun i =>
        Nat.sub_add_cancel ((Nat.le_add_left (a i) n).trans (hpoint i))
      exact ⟨u, fun i => Nat.le_sub_of_add_le (hpoint i), by rw [forward_add_eq, heq]⟩)
      (hz (n + m))

theorem tailOrbitLimit_commonFuture_eq {d : ℕ} {A : Type*} [TopologicalSpace A]
    {x y : Quadrant d → A} (h : CommonFuture x y) : tailOrbitLimit x = tailOrbitLimit y := by
  obtain ⟨a, b, hab⟩ := h
  rw [← tailOrbitLimit_forward_eq x a, ← tailOrbitLimit_forward_eq y b, hab]

theorem forward_mem_tailOrbitLimit {d : ℕ} {A : Type*} [TopologicalSpace A]
    (x : Quadrant d → A) (a : Quadrant d) {z : Quadrant d → A}
    (hz : z ∈ tailOrbitLimit x) : forward a z ∈ tailOrbitLimit x := by
  have h (n : ℕ) : forward a z ∈ closure (tailOrbitSites (forward a x) n) := by
    rw [← tailOrbitSites_forward_image x a n]
    exact closure_subset_preimage_closure_image (forward_continuous a) (Set.mem_iInter.mp hz n)
  rw [← tailOrbitLimit_forward_eq x a]
  exact Set.mem_iInter.mpr h


theorem forward_surjective_on_tailOrbitLimit {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (x : Quadrant d → A) (a : Quadrant d) {z : Quadrant d → A}
    (hz : z ∈ tailOrbitLimit x) :
    ∃ w ∈ tailOrbitLimit x, forward a w = z := by
  let T (n : ℕ) : Set (Quadrant d → A) :=
    closure (tailOrbitSites x n) ∩ (forward a) ⁻¹' {z}
  have closed (n : ℕ) : IsClosed (T n) :=
    isClosed_closure.inter (isClosed_singleton.preimage (forward_continuous a))
  have hnon (n : ℕ) : (T n).Nonempty := by
    have sub : tailOrbitSites (forward a x) n ⊆ forward a '' closure (tailOrbitSites x n) := by
      rw [← tailOrbitSites_forward_image x a n]
      exact Set.image_mono subset_closure
    have hci : IsClosed (forward a '' closure (tailOrbitSites x n)) :=
      (isClosed_closure.isCompact.image (forward_continuous a)).isClosed
    have member : z ∈ closure (tailOrbitSites (forward a x) n) := by
      rw [← tailOrbitLimit_forward_eq x a] at hz
      exact Set.mem_iInter.mp hz n
    obtain ⟨w, hw, heq⟩ := closure_minimal sub hci member
    exact ⟨w, hw, heq⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n => Set.inter_subset_inter_left _ (closure_mono (tailOrbitSites_antitone x (Nat.le_succ n))))
    hnon (closed 0).isCompact closed
  exact ⟨w, Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hw n).1, (Set.mem_iInter.mp hw 0).2⟩

theorem tailOrbitLimit_hits_iff_cofinal {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A]
    (x : Quadrant d → A) {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    (tailOrbitLimit x ∩ U).Nonempty ↔ IsCofinal (fun u => forward u x ∈ U) := by
  constructor
  · rintro ⟨z, hzK, hzU⟩ n
    have hin : z ∈ closure (tailOrbitSites x n) := Set.mem_iInter.mp hzK n
    obtain ⟨y, hyU, ⟨u, hu, rfl⟩⟩ := mem_closure_iff.mp hin U hU.2 hzU
    exact ⟨u, hu, hyU⟩
  · intro h
    let T (n : ℕ) := closure (tailOrbitSites x n ∩ U)
    have hnon (n : ℕ) : (T n).Nonempty := by
      obtain ⟨u, hu, hy⟩ := h n
      exact ⟨forward u x, subset_closure ⟨⟨u, hu, rfl⟩, hy⟩⟩
    have dec (n : ℕ) : T (n + 1) ⊆ T n :=
      closure_mono (Set.inter_subset_inter_left _ (tailOrbitSites_antitone x (Nat.le_succ n)))
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T dec
      hnon isClosed_closure.isCompact (fun _ => isClosed_closure)
    refine ⟨z, Set.mem_iInter.mpr ?_, closure_minimal Set.inter_subset_right hU.1
      (Set.mem_iInter.mp hz 0)⟩
    intro n
    exact closure_mono Set.inter_subset_left (Set.mem_iInter.mp hz n)

theorem measurableSet_tailOrbitLimit_hits {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    MeasurableSet {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Nonempty} := by
  have he : {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Nonempty} =
      ⋂ n : ℕ, ⋃ u : Quadrant d, {x | (∀ i, n ≤ u i) ∧ forward u x ∈ U} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, IsCofinal] using
      tailOrbitLimit_hits_iff_cofinal x hU
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u => ?_
  by_cases hu : ∀ i, n ≤ u i
  · have eq : {x : Quadrant d → A | (∀ i, n ≤ u i) ∧ forward u x ∈ U} = (forward u) ⁻¹' U := by
      ext x
      simp [hu]
    rw [eq]
    exact hU.2.measurableSet.preimage (forward_measurable u)
  · simp [hu]

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.OrbitLimits

-- BEGIN COMPLETE MODULE ComparisonProof.OrbitCounts
section
                                  
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def probeCylinder {J X : Type*} (obs : J → X → Bool) (spec : List (J × Bool)) : Set X :=
  {x | ∀ q ∈ spec, obs q.1 x = q.2}

@[simp] theorem mem_probeCylinder_nil {J X : Type*} (obs : J → X → Bool) (x : X) :
    x ∈ probeCylinder obs [] := by simp [probeCylinder]

theorem probeCylinder_cons {J X : Type*} (obs : J → X → Bool) (q : J × Bool)
    (spec : List (J × Bool)) :
    probeCylinder obs (q :: spec) = {x | obs q.1 x = q.2} ∩ probeCylinder obs spec := by
  ext x
  simp [probeCylinder, or_imp, forall_and]

theorem probeEq_isClopen {X : Type*} [TopologicalSpace X] {p : X → Bool}
    (h : Continuous p) (b : Bool) : IsClopen {x | p x = b} :=
  ⟨isClosed_singleton.preimage h, (isOpen_discrete {b}).preimage h⟩

theorem probeCylinder_isClopen {J X : Type*} [TopologicalSpace X] (obs : J → X → Bool)
    (hc : ∀ j, Continuous (obs j)) (p : List (J × Bool)) :
    IsClopen (probeCylinder obs p) := by
  induction p with
  | nil =>
    have eq : probeCylinder obs [] = Set.univ := by ext x; simp
    rw [eq]
    exact isClopen_univ
  | cons q p ih =>
    rw [probeCylinder_cons]
    exact (probeEq_isClopen (hc q.1) q.2).inter ih

def setAtLeast {X : Type*} (K : Set X) (n : ℕ) : Prop :=
  ∃ f : Fin n → X, Function.Injective f ∧ ∀ i, f i ∈ K

theorem setAtLeast_iff_ncard {X : Type*} {K : Set X} (hK : K.Finite) (n : ℕ) :
    setAtLeast K n ↔ n ≤ K.ncard := by
  classical
  letI : Fintype K := hK.fintype
  have card : Fintype.card K = K.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  constructor
  · rintro ⟨f, hf, hmem⟩
    let g (i : Fin n) : K := ⟨f i, hmem i⟩
    have inj : Function.Injective g := by
      intro a b h
      exact hf (congrArg Subtype.val h)
    simpa only [Fintype.card_fin, card] using Fintype.card_le_of_injective g inj
  · intro hn
    let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
    have hn' : n ≤ Fintype.card K := card.symm ▸ hn
    let g (i : Fin n) : K := e.symm (Fin.castLE hn' i)
    have inj : Function.Injective g := e.symm.injective.comp (Fin.castLE_injective hn')
    exact ⟨fun i => (g i).val, Subtype.val_injective.comp inj, fun i => (g i).property⟩

theorem setInfinite_iff_setAtLeast {X : Type*} (K : Set X) :
    K.Infinite ↔ ∀ n, setAtLeast K n := by
  constructor
  · intro hi n
    obtain ⟨S, hS, hc⟩ := hi.exists_subset_card_eq n
    have hfinite := S.finite_toSet
    have eq : (↑S : Set X).ncard = n := by simpa using hc
    obtain ⟨f, hinj, hf⟩ :=
      (setAtLeast_iff_ncard hfinite n).mpr (le_of_eq eq.symm)
    exact ⟨f, hinj, fun i => hS (hf i)⟩
  · intro hu hf
    have h := (setAtLeast_iff_ncard hf (K.ncard + 1)).mp (hu _)
    omega

theorem setAtLeast_iff_cylinders {J X : Type*} (obs : J → X → Bool)
    (hsep : ∀ {x y : X}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    (K : Set X) (n : ℕ) :
    setAtLeast K n ↔ ∃ p : Fin n → List (J × Bool),
      Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
        ∀ i, (K ∩ probeCylinder obs (p i)).Nonempty := by
  classical
  constructor
  · rintro ⟨f, hinj, hmem⟩
    let D := Σ i : Fin n, {j : Fin n // i ≠ j}
    let sep (x : D) : J := Classical.choose (hsep (fun h => x.2.property (hinj h)))
    let I : Finset J := Finset.univ.image sep
    let p (i : Fin n) : List (J × Bool) := I.toList.map (fun j => (j, obs j (f i)))
    refine ⟨p, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      let k : D := ⟨i, j, hij⟩
      let t := sep k
      have key : obs t (f i) ≠ obs t (f j) :=
        Classical.choose_spec (hsep (fun h => k.2.property (hinj h)))
      have ht : t ∈ I := Finset.mem_image_of_mem sep (Finset.mem_univ k)
      have at_i := hxi (t, obs t (f i))
        (List.mem_map.mpr ⟨t, (Finset.mem_toList).mpr ht, rfl⟩)
      have at_j := hxj (t, obs t (f j))
        (List.mem_map.mpr ⟨t, (Finset.mem_toList).mpr ht, rfl⟩)
      exact key (at_i.symm.trans at_j)
    · intro i
      refine ⟨f i, hmem i, ?_⟩
      intro q hq
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      rfl
  · rintro ⟨p, hpair, hhit⟩
    choose f hf using hhit
    refine ⟨f, ?_, fun i => (hf i).1⟩
    intro i j he
    by_contra hij
    exact (Set.disjoint_left.mp (hpair hij)) (hf i).2 (by simpa only [he] using (hf j).2)

theorem measurableSet_tailOrbitAtLeast {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {U : Set (Quadrant d → A)} (hU : IsClopen U) (n : ℕ) :
    MeasurableSet {x : Quadrant d → A | setAtLeast (tailOrbitLimit x ∩ U) n} := by
  have eq : {x : Quadrant d → A | setAtLeast (tailOrbitLimit x ∩ U) n} =
      ⋃ p : Fin n → List (J × Bool), {x |
        Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
          ∀ i, (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iUnion, Set.inter_assoc] using
      setAtLeast_iff_cylinders obs hsep (tailOrbitLimit x ∩ U) n
  rw [eq]
  apply MeasurableSet.iUnion
  intro p
  by_cases hp : Pairwise (fun i j => Disjoint (probeCylinder obs (p i)) (probeCylinder obs (p j)))
  · have he : {x : Quadrant d → A | Pairwise (fun i j => Disjoint
        (probeCylinder obs (p i)) (probeCylinder obs (p j))) ∧
        ∀ i, (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} =
        ⋂ i, {x | (tailOrbitLimit x ∩ (U ∩ probeCylinder obs (p i))).Nonempty} := by
      ext x
      simp [hp]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_tailOrbitLimit_hits (hU.inter (probeCylinder_isClopen obs hc (p i)))
  · simp [hp]

theorem measurableSet_tailOrbitInfinite {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {U : Set (Quadrant d → A)} (hU : IsClopen U) :
    MeasurableSet {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Infinite} := by
  have eq : {x : Quadrant d → A | (tailOrbitLimit x ∩ U).Infinite} =
      ⋂ n, {x | setAtLeast (tailOrbitLimit x ∩ U) n} := by
    ext x
    simpa only [Set.mem_setOf_eq, Set.mem_iInter] using
      setInfinite_iff_setAtLeast (tailOrbitLimit x ∩ U)
  rw [eq]
  exact MeasurableSet.iInter fun n => measurableSet_tailOrbitAtLeast obs hc hsep hU n


theorem measurable_tailOrbit_ncard {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y) :
    Measurable fun x : Quadrant d → A => (tailOrbitLimit x).ncard := by
  let InfiniteTail := {x : Quadrant d → A | (tailOrbitLimit x).Infinite}
  let Enough (n : ℕ) := {x : Quadrant d → A | setAtLeast (tailOrbitLimit x) n}
  have hinf : MeasurableSet InfiniteTail := by
    simpa [InfiniteTail] using measurableSet_tailOrbitInfinite obs hc hsep isClopen_univ
  have henough (n : ℕ) : MeasurableSet (Enough n) := by
    simpa [Enough] using measurableSet_tailOrbitAtLeast obs hc hsep isClopen_univ n
  apply measurable_to_countable'
  intro n
  have eq : (fun x : Quadrant d → A => (tailOrbitLimit x).ncard) ⁻¹' {n} =
      (InfiniteTailᶜ ∩ Enough n ∩ (Enough (n + 1))ᶜ) ∪
      (if n = 0 then InfiniteTail else ∅) := by
    classical
    ext x
    change (tailOrbitLimit x).ncard = n ↔ _
    by_cases h : (tailOrbitLimit x).Finite
    · simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      have ni : x ∉ InfiniteTail := fun hi => hi h
      have good (k : ℕ) : x ∈ Enough k ↔ k ≤ (tailOrbitLimit x).ncard :=
        setAtLeast_iff_ncard h k
      have nfalse : x ∉ (if n = 0 then InfiniteTail else ∅) := by
        split <;> simp_all
      rw [good n, good (n + 1)]
      simp [ni, nfalse]
      omega
    · have hi : x ∈ InfiniteTail := h
      rw [(show (tailOrbitLimit x).Infinite from h).ncard]
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hi, not_true_eq_false,
        false_and, false_or]
      by_cases hn : n = 0
      · simp [hn, hi]
      · simp [hn, Ne.symm hn]
  rw [eq]
  refine ((hinf.compl.inter (henough n)).inter (henough (n + 1)).compl).union ?_
  split
  · exact hinf
  · exact MeasurableSet.empty

/-- Reading each bit at each site separates Cantor-valued arrays by clopen tests. -/
def cantorArrayProbe {d : ℕ} (q : Quadrant d × ℕ) (x : Quadrant d → Cantor) : Bool :=
  x q.1 q.2

theorem cantorArrayProbe_continuous {d : ℕ} (q : Quadrant d × ℕ) :
    Continuous (cantorArrayProbe q) :=
  (continuous_apply q.2).comp (continuous_apply q.1)

theorem cantorArrayProbe_separates {d : ℕ} {x y : Quadrant d → Cantor} (h : x ≠ y) :
    ∃ q, cantorArrayProbe q x ≠ cantorArrayProbe q y := by
  by_contra! he
  exact h (funext fun u => funext fun j => he (u, j))

theorem measurable_cantorTailOrbit_ncard (d : ℕ) :
    Measurable fun x : Quadrant d → Cantor => (tailOrbitLimit x).ncard :=
  measurable_tailOrbit_ncard cantorArrayProbe cantorArrayProbe_continuous cantorArrayProbe_separates

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.OrbitCounts

-- BEGIN COMPLETE MODULE ComparisonProof.OrbitLabelSplit
section
                                  
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def labelSplit {J X : Type*} (obs : J → X → Bool) (K : Set X)
    (spec : List (J × Bool)) (q : J × Bool) : Prop :=
  (K ∩ probeCylinder obs (q :: spec)).Infinite ∧
    (K ∩ probeCylinder obs ((q.1, !q.2) :: spec)).Nonempty

theorem exists_labelSplit {J X : Type*} (obs : J → X → Bool)
    (hsep : ∀ {x y : X}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    {K : Set X} {spec : List (J × Bool)} (h : (K ∩ probeCylinder obs spec).Infinite) :
    ∃ q, labelSplit obs K spec q := by
  obtain ⟨f, hf, hmem⟩ := (setInfinite_iff_setAtLeast _).mp h 2
  let x := f 0
  let y := f 1
  have hx : x ∈ K ∩ probeCylinder obs spec := hmem 0
  have hy : y ∈ K ∩ probeCylinder obs spec := hmem 1
  have different : x ≠ y := fun he => (by decide : (0 : Fin 2) ≠ 1) (hf he)
  obtain ⟨j, hj⟩ := hsep different
  let b := obs j x
  let L := K ∩ probeCylinder obs ((j, b) :: spec)
  let R := K ∩ probeCylinder obs ((j, !b) :: spec)
  have hyb : obs j y = !b := by
    dsimp [b]
    cases h₁ : obs j x <;> cases h₂ : obs j y <;> simp_all
  have hL : L.Nonempty :=
    ⟨x, hx.1, by rw [probeCylinder_cons]; exact ⟨rfl, hx.2⟩⟩
  have hR : R.Nonempty :=
    ⟨y, hy.1, by rw [probeCylinder_cons]; exact ⟨hyb, hy.2⟩⟩
  have cover : L ∪ R = K ∩ probeCylinder obs spec := by
    ext z
    simp only [L, R, probeCylinder_cons, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    cases e : obs j z <;> cases b <;> simp_all
  by_cases hli : L.Infinite
  · exact ⟨(j, b), hli, hR⟩
  · have hfin : L.Finite := Classical.not_not.mp hli
    have hri : R.Infinite := fun hfR => h (cover ▸ hfin.union hfR)
    refine ⟨(j, !b), hri, ?_⟩
    simpa [labelSplit, Bool.not_not, L] using hL

theorem measurableSet_tailLabelSplit {d : ℕ} {A J : Type*} [Countable J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y)
    (spec : List (J × Bool)) (q : J × Bool) :
    MeasurableSet {x : Quadrant d → A | labelSplit obs (tailOrbitLimit x) spec q} :=
  (measurableSet_tailOrbitInfinite obs hc hsep (probeCylinder_isClopen obs hc (q :: spec))).inter
    (measurableSet_tailOrbitLimit_hits (probeCylinder_isClopen obs hc ((q.1, !q.2) :: spec)))

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.OrbitLabelSplit

-- BEGIN COMPLETE MODULE ComparisonProof.CountableSelection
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

theorem least_index_eq_of_iff {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∃ n, P n) (hQ : ∃ n, Q n) (h : ∀ n, P n ↔ Q n) :
    Nat.find hP = Nat.find hQ :=
  le_antisymm (Nat.find_min' hP ((h _).mpr (Nat.find_spec hQ)))
    (Nat.find_min' hQ ((h _).mp (Nat.find_spec hP)))

theorem measurable_countable_eval {X I A : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace A] {f : X → I → A} {index : X → I}
    (hf : Measurable f) (hi : Measurable index) : Measurable fun x => f x (index x) := by
  intro s hs
  exact measurableSet_countable_choice_test hi
    (fun i => ((measurable_pi_apply i).comp hf) hs)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.CountableSelection

-- BEGIN COMPLETE MODULE ComparisonProof.OrbitLabels
section
                                      
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

set_option maxHeartbeats 1400000 in
/-- The tail-limit partition gives a Borel label whose every value occurs
in every translated orthant on the infinite-tail stratum. -/
theorem exists_cofinal_tailLabel {d : ℕ} {A J : Type*} [Countable J] [Nonempty J]
    [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (obs : J → (Quadrant d → A) → Bool) (hc : ∀ j, Continuous (obs j))
    (hsep : ∀ {x y : Quadrant d → A}, x ≠ y → ∃ j, obs j x ≠ obs j y) :
    ∃ label : InfiniteTailOrbitArray d A → ℕ, Measurable label ∧
      ∀ (x : InfiniteTailOrbitArray d A) (a : Quadrant d) (j : ℕ),
        ∃ (u : Quadrant d) (z : InfiniteTailOrbitArray d A),
          (∀ i, a i ≤ u i) ∧ z.val = forward u x.val ∧ label z = j := by
  classical
  let X := InfiniteTailOrbitArray d A
  let K (x : X) := tailOrbitLimit x.val
  let Q := J × Bool
  let L := List Q
  letI : Encodable Q := Encodable.ofCountable Q
  letI : MeasurableSpace Q := ⊤
  letI : MeasurableSingletonClass Q := ⟨fun _ => trivial⟩
  letI : MeasurableSpace L := ⊤
  letI : MeasurableSingletonClass L := ⟨fun _ => trivial⟩
  let dflt : Q := (Classical.choice (inferInstance : Nonempty J), false)
  let named (k : ℕ) : Q := (Encodable.decode k : Option Q).getD dflt
  have named_eq (q : Q) : named (Encodable.encode q) = q := by
    simp [named, Encodable.encodek]
  let ok (x : X) (l : L) (n : ℕ) := labelSplit obs (K x) l (named n)
  have exists_ok (x : X) (l : L) (hi : (K x ∩ probeCylinder obs l).Infinite) :
      ∃ n, ok x l n := by
    obtain ⟨q, hq⟩ := exists_labelSplit obs hsep hi
    refine ⟨Encodable.encode q, ?_⟩
    change labelSplit obs (K x) l (named (Encodable.encode q))
    rwa [named_eq]
  let select (x : X) (l : L) : Q :=
    if h : ∃ n, ok x l n then named (Nat.find h) else dflt
  have select_good (x : X) (l : L) (h : ∃ n, ok x l n) :
      labelSplit obs (K x) l (select x l) := by
    change labelSplit obs (K x) l
      (if h : ∃ n, ok x l n then named (Nat.find h) else dflt)
    rw [dif_pos h]
    exact Nat.find_spec h
  let stage (x : X) : ℕ → L :=
    Nat.rec [] (fun _ l => select x l :: l)
  let pick (x : X) (n : ℕ) := select x (stage x n)
  let dropped (x : X) (n : ℕ) := ((pick x n).1, !(pick x n).2) :: stage x n
  have good (x : X) (n : ℕ) : (K x ∩ probeCylinder obs (stage x n)).Infinite := by
    induction n with
    | zero => simpa [stage, probeCylinder, K] using x.property
    | succ n hn => exact (select_good x (stage x n) (exists_ok x (stage x n) hn)).1
  have hit (x : X) (n : ℕ) : (K x ∩ probeCylinder obs (dropped x n)).Nonempty :=
    (select_good x (stage x n) (exists_ok x _ (good x n))).2
  have hstep (n : ℕ) (hm : Measurable fun x : X => stage x n) :
      Measurable fun x : X => pick x n := by
    have ex (x : X) : ∃ k, ok x (stage x n) k := exists_ok x _ (good x n)
    have htests (k : ℕ) : MeasurableSet {x : X | ok x (stage x n) k} := by
      refine measurableSet_countable_choice_test (P := fun l x => ok x l k) hm ?_
      intro l
      exact (measurableSet_tailLabelSplit obs hc hsep l (named k)).preimage measurable_subtype_coe
    have hmed : Measurable fun x : X => named (Nat.find (ex x)) :=
      (measurable_of_countable named).comp (measurable_find ex htests)
    convert hmed using 1
    funext x
    change (if h : ∃ k, ok x (stage x n) k then named (Nat.find h) else dflt) = _
    rw [dif_pos (ex x)]
  have hstage (n : ℕ) : Measurable fun x : X => stage x n := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (measurable_of_countable (fun p : Q × L => p.1 :: p.2)).comp
        ((hstep n ih).prodMk ih)
  have hdrop (n : ℕ) : Measurable fun x : X => dropped x n :=
    (measurable_of_countable (fun p : Q × L => (p.1.1, !p.1.2) :: p.2)).comp
      ((hstep n (hstage n)).prodMk (hstage n))
  have select_eq {x y : X} (he : K x = K y) (l : L) (hx : ∃ k, ok x l k)
      (hy : ∃ k, ok y l k) : select x l = select y l := by
    have hk (k : ℕ) : ok x l k ↔ ok y l k := by
      change labelSplit obs (K x) l (named k) ↔ labelSplit obs (K y) l (named k)
      rw [he]
    have hfind := least_index_eq_of_iff hx hy hk
    change (if h : ∃ k, ok x l k then named (Nat.find h) else dflt) =
      (if h : ∃ k, ok y l k then named (Nat.find h) else dflt)
    rw [dif_pos hx, dif_pos hy, hfind]
  have stages_eq {x y : X} (he : K x = K y) (n : ℕ) : stage x n = stage y n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change select x (stage x n) :: stage x n = select y (stage y n) :: stage y n
      have hx := exists_ok x _ (good x n)
      have hy : ∃ k, ok y (stage x n) k := ih.symm ▸ exists_ok y _ (good y n)
      rw [← ih, select_eq he (stage x n) hx hy]
  have picks_eq {x y : X} (he : K x = K y) (n : ℕ) : pick x n = pick y n := by
    let es := stages_eq he n
    change select x (stage x n) = select y (stage y n)
    have hx := exists_ok x _ (good x n)
    have hy : ∃ k, ok y (stage x n) k := es.symm ▸ exists_ok y _ (good y n)
    rw [← es, select_eq he (stage x n) hx hy]
  have drops_eq {x y : X} (he : K x = K y) (n : ℕ) : dropped x n = dropped y n := by
    change ((pick x n).1, !(pick x n).2) :: stage x n =
      ((pick y n).1, !(pick y n).2) :: stage y n
    rw [picks_eq he n, stages_eq he n]
  have kept (x : X) (n m : ℕ) (hnm : n < m) : pick x n ∈ stage x m := by
    induction m with
    | zero => omega
    | succ m ih =>
      change pick x n ∈ pick x m :: stage x m
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hnm) with hn | he
      · exact List.mem_cons_of_mem _ (ih hn)
      · subst m
        exact List.mem_cons_self
  have exclusive (x : X) {n m : ℕ}
      (hn : x.val ∈ probeCylinder obs (dropped x n))
      (hm : x.val ∈ probeCylinder obs (dropped x m)) : n = m := by
    have impossible (i j : ℕ) (hij : i < j)
        (hi : x.val ∈ probeCylinder obs (dropped x i))
        (hj : x.val ∈ probeCylinder obs (dropped x j)) : False := by
      have h1 : obs (pick x i).1 x.val = !(pick x i).2 :=
        hi ((pick x i).1, !(pick x i).2) List.mem_cons_self
      have h2 : obs (pick x i).1 x.val = (pick x i).2 :=
        hj (pick x i) (List.mem_cons_of_mem _ (kept x i j hij))
      have oppose (b : Bool) : b ≠ !b := by
        cases b <;> decide
      exact oppose _ (h2.symm.trans h1)
    rcases lt_trichotomy n m with h | h | h
    · exact (impossible n m h hn hm).elim
    · exact h
    · exact (impossible m n h hm hn).elim
  let exited (x : X) (n : ℕ) := x.val ∈ probeCylinder obs (dropped x n)
  have hExit (n : ℕ) : MeasurableSet {x : X | exited x n} :=
    measurableSet_countable_choice_test (hdrop n) (fun l =>
      (probeCylinder_isClopen obs hc l).2.measurableSet.preimage measurable_subtype_coe)
  let task (x : X) (n : ℕ) := exited x n ∨ n = 0 ∧ ∀ j, ¬ exited x j
  have taskExists (x : X) : ∃ n, task x n := by
    by_cases h : ∃ n, exited x n
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, fun n hn => h ⟨n, hn⟩⟩⟩
  let label (x : X) := Nat.find (taskExists x)
  have hlabel : Measurable label := by
    refine measurable_find taskExists fun n => ?_
    have hnone : MeasurableSet {x : X | ∀ j, ¬ exited x j} := by
      rw [show {x : X | ∀ j, ¬ exited x j} = ⋂ j, {x : X | exited x j}ᶜ by
        ext x; simp]
      exact MeasurableSet.iInter fun j => (hExit j).compl
    change MeasurableSet ({x : X | exited x n} ∪
      {x : X | n = 0 ∧ ∀ j, ¬ exited x j})
    refine (hExit n).union ?_
    by_cases eq : n = 0 <;> simp [eq, hnone]
  refine ⟨label, hlabel, ?_⟩
  intro x a j
  classical
  let n := Finset.univ.sup a
  have hU := probeCylinder_isClopen obs hc (dropped x j)
  obtain ⟨u, hu, hm⟩ := (tailOrbitLimit_hits_iff_cofinal x.val hU).mp (hit x j) n
  let z : X := ⟨forward u x.val, (tailOrbitLimit_forward_eq x.val u).symm ▸ x.property⟩
  have kz : K z = K x := tailOrbitLimit_forward_eq x.val u
  have extz : exited z j := by
    change z.val ∈ probeCylinder obs (dropped z j)
    rw [drops_eq kz j]
    exact hm
  have same : label z = j := by
    have ws := Nat.find_spec (taskExists z)
    rcases ws with hw | hf
    · exact exclusive z hw extz
    · exact (hf.2 j extz).elim
  exact ⟨u, z, fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans (hu i), rfl, same⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.OrbitLabels

-- BEGIN COMPLETE MODULE ComparisonProof.InfiniteProduct
section
                                  
                                

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def InfiniteCantorRel (d : ℕ) (x y : InfiniteTailOrbitArray d Cantor) : Prop :=
  CommonFuture x.val y.val

def infiniteTailForward {d : ℕ} {A : Type*} [TopologicalSpace A] (u : Quadrant d)
    (x : InfiniteTailOrbitArray d A) : InfiniteTailOrbitArray d A :=
  ⟨forward u x.val, (tailOrbitLimit_forward_eq x.val u).symm ▸ x.property⟩

theorem infiniteTailForward_measurable {d : ℕ} {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (u : Quadrant d) : Measurable (infiniteTailForward (A := A) u) :=
  ((forward_measurable u).comp measurable_subtype_coe).subtype_mk

abbrev ThreeBits := Bool × Bool × Bool

def threeBitCode (a : ThreeBits) (i : Fin 3) : Bool :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else a.2.2

theorem threeBitCode_injective : Function.Injective threeBitCode := by
  intro x y he
  exact Prod.ext (by simpa [threeBitCode] using congrFun he (0 : Fin 3))
    (Prod.ext (by simpa [threeBitCode] using congrFun he (1 : Fin 3))
      (by simpa [threeBitCode] using congrFun he (2 : Fin 3)))

/-- The third track reads a parameter real at each vertical level.
Every bit of that real is visible beyond any spatial crop. -/
theorem infiniteCantorProduct_to_binary (d : ℕ) :
    BorelReducible (ProdRel (InfiniteCantorRel d) E1) (ShiftRel (d + 1) Bool) := by
  obtain ⟨label, labelMeas, occur⟩ := exists_cofinal_tailLabel
    (cantorArrayProbe (d := d)) cantorArrayProbe_continuous cantorArrayProbe_separates
  obtain ⟨word, hw⟩ := exists_separatingWord
  let X := InfiniteTailOrbitArray d Cantor × (ℕ → Cantor)
  let triple (p : X) (u : Quadrant (d + 1)) : ThreeBits :=
    ((cantorTwoTracks word p.1.val u).1, (cantorTwoTracks word p.1.val u).2,
      p.2 (lastSite u) (label (infiniteTailForward (frontSite u) p.1)))
  have hmeas : Measurable triple := by
    apply measurable_pi_lambda
    intro u
    have track : Measurable fun p : X => cantorTwoTracks word p.1.val u :=
      (measurable_pi_apply u).comp ((cantorTwoTracks_continuous word).measurable.comp
        (measurable_subtype_coe.comp measurable_fst))
    have idx : Measurable fun p : X => label (infiniteTailForward (frontSite u) p.1) :=
      labelMeas.comp ((infiniteTailForward_measurable (frontSite u)).comp measurable_fst)
    exact (measurable_fst.comp track).prodMk ((measurable_snd.comp track).prodMk
      (measurable_countable_eval ((measurable_pi_apply (lastSite u)).comp measurable_snd) idx))
  have main : BorelReducible (ProdRel (InfiniteCantorRel d) E1)
      (ShiftRel (d + 1) ThreeBits) := by
    refine ⟨triple, hmeas, ?_⟩
    intro x y
    constructor
    · rintro ⟨⟨a, b, hEq⟩, ⟨n, hn⟩⟩
      refine ⟨joinSite a n, joinSite b n, ?_⟩
      funext u
      have eq : forward (frontSite u + a) x.1.val = forward (frontSite u + b) y.1.val := by
        simpa only [forward_add_eq] using congrArg (forward (frontSite u)) hEq
      have labels : label (infiniteTailForward (frontSite u + a) x.1) =
          label (infiniteTailForward (frontSite u + b) y.1) :=
        congrArg label (Subtype.ext eq)
      have xy : x.1.val (frontSite u + a) = y.1.val (frontSite u + b) := congrFun hEq (frontSite u)
      have ab := hn (lastSite u + n) (Nat.le_add_left n (lastSite u))
      simp only [forward, triple, cantorTwoTracks, frontSite_add, lastSite_add,
        frontSite_joinSite, lastSite_joinSite, xy, labels, ab]
    · rintro ⟨a, b, hEq⟩
      have tracks : forward a (cantorTwoTracks word x.1.val) =
          forward b (cantorTwoTracks word y.1.val) := by
        funext u
        exact Prod.ext (congrArg (fun p : ThreeBits => p.1) (congrFun hEq u))
          (congrArg (fun p : ThreeBits => p.2.1) (congrFun hEq u))
      obtain ⟨vEq, hfront⟩ := cantorTwoTracks_recovers_crops hw tracks
      refine ⟨⟨frontSite a, frontSite b, hfront⟩, lastSite a, ?_⟩
      intro t ht
      funext j
      obtain ⟨s, z, hs, hz, hj⟩ := occur x.1 (frontSite a) j
      let u : Quadrant d := fun i => s i - frontSite a i
      have ha : u + frontSite a = s := funext fun i => Nat.sub_add_cancel (hs i)
      have crop : forward s x.1.val = forward (u + frontSite b) y.1.val := by
        rw [← ha, ← forward_add_eq, ← forward_add_eq, hfront]
      have hx : infiniteTailForward (u + frontSite a) x.1 = z :=
        Subtype.ext (by rw [ha, hz]; rfl)
      have hy : infiniteTailForward (u + frontSite b) y.1 = z :=
        Subtype.ext (crop.symm.trans hz.symm)
      have te : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
      have te' : t - lastSite a + lastSite b = t := by rwa [← vEq]
      have bit := congrArg (fun p : ThreeBits => p.2.2) (congrFun hEq (joinSite u (t - lastSite a)))
      simpa only [forward, triple, frontSite_add, lastSite_add, frontSite_joinSite,
        lastSite_joinSite, hx, hy, hj, te, te'] using bit
  exact main.trans (markerPack_reduces (Fin.last d) threeBitCode_injective)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.InfiniteProduct

-- BEGIN COMPLETE MODULE ComparisonProof.FiniteTail
section
                                  
                               
                                         
                                

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A coordinate shift on a finite tail limit set is a permutation;
the factorial of the set's size is a period. -/
theorem forward_axis_factorial_fixes_tailOrbit {d : ℕ} {A : Type*}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (x : Quadrant d → A) (hK : (tailOrbitLimit x).Finite)
    (i : Fin d) {z : Quadrant d → A} (hz : z ∈ tailOrbitLimit x) :
    forward (axisSite i ((tailOrbitLimit x).ncard.factorial)) z = z := by
  classical
  let K := tailOrbitLimit x
  letI : Fintype K := hK.fintype
  let g (w : K) : K :=
    ⟨forward (axisSite i 1) w.val, forward_mem_tailOrbitLimit x (axisSite i 1) w.property⟩
  have surj : Function.Surjective g := by
    intro w
    obtain ⟨v, hv, eq⟩ := forward_surjective_on_tailOrbitLimit x (axisSite i 1) w.property
    exact ⟨⟨v, hv⟩, Subtype.ext eq⟩
  let perm : Equiv.Perm K := Equiv.ofBijective g
    ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  have iterate (n : ℕ) (w : K) :
      ((perm ^ n) w).val = forward (axisSite i n) w.val := by
    induction n generalizing w with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, axisSite_zero]
      funext j
      simp [forward]
    | succ n ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      change forward (axisSite i n) (forward (axisSite i 1) w.val) =
        forward (axisSite i (n + 1)) w.val
      rw [forward_add_eq, axisSite_add]
  have pow1 : perm ^ Fintype.card (Equiv.Perm K) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact pow_card_eq_one'
  rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at pow1
  let w : K := ⟨z, hz⟩
  have eq := congrArg (fun e : Equiv.Perm K => (e w).val) pow1
  simpa only [iterate, Equiv.Perm.one_apply] using eq

theorem finiteTail_bit_eventually_agrees {d : ℕ} (x : Quadrant d → Cantor)
    (hK : (tailOrbitLimit x).Finite) (i : Fin d) (j : ℕ) :
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ k, n ≤ u k) →
      x u j = x (u + axisSite i ((tailOrbitLimit x).ncard.factorial)) j := by
  let v := axisSite i ((tailOrbitLimit x).ncard.factorial)
  let U := {z : Quadrant d → Cantor | z 0 j ≠ z v j}
  have eqU : U =
      ({z : Quadrant d → Cantor | z 0 j = true} ∩ {z | z v j = false}) ∪
      ({z : Quadrant d → Cantor | z 0 j = false} ∩ {z | z v j = true}) := by
    ext z
    change (z 0 j ≠ z v j) ↔ _
    cases e₁ : z 0 j <;> cases e₂ : z v j <;> simp [e₁, e₂]
  have hU : IsClopen U := by
    rw [eqU]
    exact ((probeEq_isClopen (cantorArrayProbe_continuous (0, j)) true).inter
      (probeEq_isClopen (cantorArrayProbe_continuous (v, j)) false)).union
      ((probeEq_isClopen (cantorArrayProbe_continuous (0, j)) false).inter
      (probeEq_isClopen (cantorArrayProbe_continuous (v, j)) true))
  have hm : ¬ (tailOrbitLimit x ∩ U).Nonempty := by
    rintro ⟨z, hz, hbad⟩
    have hper := congrFun (congrFun (forward_axis_factorial_fixes_tailOrbit x hK i hz) 0) j
    exact hbad (by simpa [forward, v] using hper.symm)
  have hCof := mt (tailOrbitLimit_hits_iff_cofinal x hU).mpr hm
  unfold IsCofinal at hCof
  push_neg at hCof
  obtain ⟨n, hn⟩ := hCof
  refine ⟨n, fun u hu => ?_⟩
  have h := hn u hu
  change ¬ ((forward u x) 0 j ≠ (forward u x) v j) at h
  simpa [forward, v, add_comm] using h

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FiniteTail

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsBasic
section
                                               
                                 
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def integralSite {d : ℕ} (a : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ)

@[simp] theorem integralSite_zero {d : ℕ} : integralSite (0 : Quadrant d) = 0 := rfl

@[simp] theorem integralSite_add {d : ℕ} (a b : Quadrant d) :
    integralSite (a + b) = integralSite a + integralSite b := by
  funext i
  change ((a i + b i : ℕ) : ℤ) = (a i : ℤ) + (b i : ℤ)
  norm_cast

theorem integralSite_injective (d : ℕ) :
    Function.Injective (@integralSite d) := fun a b h => funext fun i =>
  Int.ofNat_inj.mp (congrFun h i)

theorem signedCrop_eq_sub {d : ℕ} (a b : Quadrant d) :
    cropDifference a b = integralSite a - integralSite b := rfl

theorem signedCrop_add {d : ℕ} (a b p q : Quadrant d) :
    cropDifference (a + p) (b + q) = cropDifference a b + cropDifference p q := by
  simp only [signedCrop_eq_sub, integralSite_add]
  abel

@[simp] theorem signedCrop_same {d : ℕ} (a : Quadrant d) :
    cropDifference a a = 0 := sub_self _

theorem signedCrop_swap {d : ℕ} (a b : Quadrant d) :
    cropDifference b a = -cropDifference a b := by
  simp [signedCrop_eq_sub]

theorem signedCrop_eq_zero_iff {d : ℕ} (a b : Quadrant d) :
    cropDifference a b = 0 ↔ a = b := by
  rw [signedCrop_eq_sub, sub_eq_zero, (integralSite_injective d).eq_iff]

theorem signedCrop_eq_iff_add {d : ℕ} (a b p q : Quadrant d) :
    cropDifference a b = cropDifference p q ↔ a + q = p + b := by
  rw [signedCrop_eq_sub, signedCrop_eq_sub, sub_eq_sub_iff_add_eq_add,
    ← integralSite_add, ← integralSite_add, (integralSite_injective d).eq_iff]

theorem quadrantForward_add {d : ℕ} {A : Type u} (p q : Quadrant d) (x : Quadrant d → A) :
    forward p (forward q x) = forward (p + q) x := by
  funext v
  simp only [forward, add_assoc]

@[simp] theorem quadrantForward_zero {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    forward (0 : Quadrant d) x = x := by
  funext v
  simp [forward]

theorem measurable_quadrantForward {d : ℕ} {A : Type u} [MeasurableSpace A] (a : Quadrant d) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)

theorem quadrantFuture_trans {d : ℕ} {A : Type u} {x y z : Quadrant d → A}
    (hxy : CommonFuture x y) (hyz : CommonFuture y z) : CommonFuture x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨p, q, hpq⟩ := hyz
  refine ⟨p + a, b + q, ?_⟩
  rw [← quadrantForward_add, hab, quadrantForward_add, add_comm p b,
    ← quadrantForward_add, hpq, quadrantForward_add]

theorem quadrantFuture_symm {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) : CommonFuture y x := by
  obtain ⟨a, b, hab⟩ := hxy
  exact ⟨b, a, hab.symm⟩

theorem quadrantFuture_shift {d : ℕ} {A : Type u} (x : Quadrant d → A) (a : Quadrant d) :
    CommonFuture x (forward a x) :=
  ⟨a, 0, (quadrantForward_zero _).symm⟩

/-- The subgroup of integral differences between two equal forward crops. -/
def periodGroup {d : ℕ} {A : Type u} (x : Quadrant d → A) : AddSubgroup (Fin d → ℤ) where
  carrier := {h | ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h}
  zero_mem' := ⟨0, 0, rfl, signedCrop_same 0⟩
  add_mem' := by
    rintro h k ⟨a, b, hab, rfl⟩ ⟨p, q, hpq, rfl⟩
    refine ⟨a + p, b + q, ?_, signedCrop_add _ _ _ _⟩
    rw [← quadrantForward_add, hpq, quadrantForward_add, add_comm a q,
      ← quadrantForward_add, hab, quadrantForward_add, add_comm q b]
  neg_mem' := by
    rintro h ⟨a, b, hab, rfl⟩
    exact ⟨b, a, hab.symm, signedCrop_swap _ _⟩

theorem mem_periodGroup {d : ℕ} {A : Type u} {x : Quadrant d → A} {h : Fin d → ℤ} :
    h ∈ periodGroup x ↔
      ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h :=
  Iff.rfl

theorem periodGroup_forward {d : ℕ} {A : Type u} (x : Quadrant d → A) (s : Quadrant d) :
    periodGroup (forward s x) = periodGroup x := by
  ext h
  simp only [mem_periodGroup, quadrantForward_add]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a + s, b + s, hab, by simp [signedCrop_add]⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, ?_, rfl⟩
    simpa only [quadrantForward_add, add_comm s] using congrArg (forward s) hab

theorem periodGroup_eq_of_commonFuture {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (h : CommonFuture x y) : periodGroup x = periodGroup y := by
  obtain ⟨a, b, hab⟩ := h
  rw [← periodGroup_forward x a, ← periodGroup_forward y b, hab]

theorem periodGroup_eq_bot_iff {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    periodGroup x = ⊥ ↔ HasFreeTranslates x := by
  constructor
  · intro h a b hab
    have ha : cropDifference a b ∈ periodGroup x := ⟨a, b, hab, rfl⟩
    exact (signedCrop_eq_zero_iff a b).mp (by simpa [h] using ha)
  · intro h
    apply le_antisymm _ bot_le
    rintro _ ⟨a, b, hab, rfl⟩
    rw [h hab, signedCrop_same]
    exact AddSubgroup.zero_mem _

theorem periodGroup_eq_iff_stratum {d : ℕ} {A : Type u} (P : AddSubgroup (Fin d → ℤ))
    (x : Quadrant d → A) :
    periodGroup x = P ↔ ∀ h, h ∈ P ↔
      ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h := by
  constructor
  · rintro rfl h
    exact mem_periodGroup
  · intro h
    ext k
    exact (h k).symm

theorem measurableSet_periodGroup_mem {d : ℕ} {A : Type u} [MeasurableSpace A]
    [MeasurableEq A] (h : Fin d → ℤ) :
    MeasurableSet {x : Quadrant d → A | h ∈ periodGroup x} := by
  classical
  rw [show {x : Quadrant d → A | h ∈ periodGroup x} =
      ⋃ a : Quadrant d, ⋃ b : Quadrant d, {x | forward a x = forward b x} ∩
      {x | cropDifference a b = h} by
    ext x
    simp [mem_periodGroup]]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  rw [show {x : Quadrant d → A | forward a x = forward b x} =
      ⋂ v : Quadrant d, {x | x (v + a) = x (v + b)} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun e v => congrFun e v, fun e => funext e⟩]
  exact MeasurableSet.iInter fun v =>
    measurableSet_eq_fun (measurable_pi_apply (v + a)) (measurable_pi_apply (v + b))

theorem measurableSet_periodGroup_eq {d : ℕ} {A : Type u} [MeasurableSpace A]
    [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) :
    MeasurableSet {x : Quadrant d → A | periodGroup x = P} := by
  classical
  rw [show {x : Quadrant d → A | periodGroup x = P} =
      ⋂ h : Fin d → ℤ, {x | h ∈ periodGroup x ↔ h ∈ P} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun e h => e ▸ Iff.rfl, AddSubgroup.ext⟩]
  apply MeasurableSet.iInter
  intro h
  by_cases hh : h ∈ P
  · simpa only [hh, iff_true] using measurableSet_periodGroup_mem (A := A) h
  · simpa only [hh, iff_false] using (measurableSet_periodGroup_mem (A := A) h).compl

theorem countable_periodSubgroups (d : ℕ) : Countable (AddSubgroup (Fin d → ℤ)) := by
  classical
  let code (s : Finset (Fin d → ℤ)) :=
    (Submodule.span ℤ (s : Set (Fin d → ℤ))).toAddSubgroup
  have hcode : Function.Surjective code := by
    intro P
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian P.toIntSubmodule
    exact ⟨s, congrArg Submodule.toAddSubgroup hs⟩
  exact hcode.countable

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsBasic

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarks
section
                                   
                                    

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def periodPositivePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (h i).toNat

def periodNegativePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (-h i).toNat

theorem signedCrop_positive_negative {d : ℕ} (h : Fin d → ℤ) :
    cropDifference (periodPositivePart h) (periodNegativePart h) = h := by
  funext i
  simp only [cropDifference, periodPositivePart, periodNegativePart]
  omega

theorem exists_diagonal_bound {d : ℕ} (a : Quadrant d) : ∃ n : ℕ, ∀ i, a i ≤ n :=
  ⟨Finset.univ.sup a, fun i => Finset.le_sup (Finset.mem_univ i)⟩

theorem isCofinal_add_iff {d : ℕ} (a : Quadrant d) (P : Quadrant d → Prop) :
    (IsCofinal fun v => P (a + v)) ↔ IsCofinal P := by
  constructor
  · intro h n
    obtain ⟨v, hv, hp⟩ := h n
    exact ⟨a + v, fun i => Nat.le_trans (hv i) (Nat.le_add_left _ _), hp⟩
  · intro h n
    obtain ⟨k, hk⟩ := exists_diagonal_bound a
    obtain ⟨u, hu, hp⟩ := h (n + k)
    have hs : a + (u - a) = u := by
      funext i
      change a i + (u i - a i) = u i
      exact Nat.add_sub_of_le (by have := hu i; have := hk i; omega)
    refine ⟨u - a, fun i => ?_, ?_⟩
    · change n ≤ u i - a i
      have := hu i
      have := hk i
      omega
    · change P (a + (u - a))
      rw [hs]
      exact hp

theorem disagrees_forward_iff {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (h : Fin d → ℤ) (u a : Quadrant d) :
    Disagrees (forward a x) h u ↔ Disagrees x h (a + u) := by
  change (x ((u + periodPositivePart h) + a) ≠ x ((u + periodNegativePart h) + a)) ↔
    (x ((a + u) + periodPositivePart h) ≠ x ((a + u) + periodNegativePart h))
  rw [show (u + periodPositivePart h) + a = a + u + periodPositivePart h by abel,
    show (u + periodNegativePart h) + a = a + u + periodNegativePart h by abel]

theorem isCofinal_disagrees_of_free {d : ℕ} {A : Type u} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) {h : Fin d → ℤ} (hn : h ≠ 0) :
    IsCofinal (Disagrees x h) := by
  classical
  intro n
  by_contra! hc
  let b : Quadrant d := fun _ => n
  have he : forward (periodPositivePart h + b) x = forward (periodNegativePart h + b) x := by
    funext v
    have hnv : ∀ i, n ≤ (v + b) i := fun i => Nat.le_add_left _ _
    have hnod := hc (v + b) hnv
    simp only [Disagrees, not_ne_iff] at hnod
    have he' : x ((v + b) + periodPositivePart h) = x ((v + b) + periodNegativePart h) := hnod
    change x (v + (periodPositivePart h + b)) = x (v + (periodNegativePart h + b))
    rw [show v + (periodPositivePart h + b) = (v + b) + periodPositivePart h by abel,
      show v + (periodNegativePart h + b) = (v + b) + periodNegativePart h by abel]
    exact he'
  have hz : periodPositivePart h = periodNegativePart h := add_right_cancel (hx he)
  apply hn
  rw [← signedCrop_positive_negative h, hz, signedCrop_same]

theorem hasCofinalLevelDisagreements_forward_iff {d : ℕ} {A : Type u}
    (x : Quadrant d → A) (L h : Fin d → ℤ) (a : Quadrant d) :
    HasCofinalLevelDisagreements (forward a x) L h ↔ HasCofinalLevelDisagreements x L h := by
  let c := NormalValue L (integralSite a)
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨c + m, (isCofinal_add_iff a _).mp ?_⟩
    unfold IsCofinal at hm ⊢
    intro n
    obtain ⟨v, hv, hval, hd⟩ := hm n
    exact ⟨v, hv, by
      change NormalValue L (integralSite (a + v)) = c + m
      change NormalValue L (integralSite v) = m at hval
      rw [integralSite_add, normalValue_add, hval],
      (disagrees_forward_iff x h v a).mp hd⟩
  · rintro ⟨m, hm⟩
    refine ⟨m - c, ?_⟩
    have hc := (isCofinal_add_iff a _).mpr hm
    intro n
    obtain ⟨v, hv, hval, hd⟩ := hc n
    refine ⟨v, hv, ?_, (disagrees_forward_iff x h v a).mpr hd⟩
    change NormalValue L (integralSite (a + v)) = m at hval
    rw [integralSite_add, normalValue_add] at hval
    change NormalValue L (integralSite v) = m - c
    change c + NormalValue L (integralSite v) = m at hval
    omega

theorem hasCofinalLevelDisagreements_commonFuture_iff {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (L h : Fin d → ℤ) (hxy : CommonFuture x y) :
    HasCofinalLevelDisagreements x L h ↔ HasCofinalLevelDisagreements y L h := by
  obtain ⟨a, b, he⟩ := hxy
  rw [← hasCofinalLevelDisagreements_forward_iff x L h a,
    ← hasCofinalLevelDisagreements_forward_iff y L h b, he]

theorem measurableSet_disagrees {d : ℕ} {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (h : Fin d → ℤ) (u : Quadrant d) :
    MeasurableSet {x : Quadrant d → A | Disagrees x h u} :=
  (measurableSet_eq_fun (measurable_pi_apply (u + periodPositivePart h))
    (measurable_pi_apply (u + periodNegativePart h))).compl

theorem measurableSet_isCofinal {d : ℕ} {X : Type u} [MeasurableSpace X]
    {P : X → Quadrant d → Prop} (hP : ∀ u, MeasurableSet {x : X | P x u}) :
    MeasurableSet {x : X | IsCofinal (P x)} := by
  rw [show {x : X | IsCofinal (P x)} =
      ⋂ n : ℕ, ⋃ u : Quadrant d, {x : X | ∀ i, n ≤ u i} ∩ {x : X | P x u} by
    ext x
    simp [IsCofinal]]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u =>
    (MeasurableSet.const _).inter (hP u)

theorem measurableSet_hasCofinalLevelDisagreements {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (L h : Fin d → ℤ) :
    MeasurableSet {x : Quadrant d → A | HasCofinalLevelDisagreements x L h} := by
  rw [show {x : Quadrant d → A | HasCofinalLevelDisagreements x L h} =
      ⋃ m : ℤ, {x | IsCofinal fun u => NormalValue L (integralSite u) = m ∧ Disagrees x h u} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rfl]
  exact MeasurableSet.iUnion fun _ => measurableSet_isCofinal fun u =>
    (MeasurableSet.const _).inter (measurableSet_disagrees h u)

/-- The quadrant action restricted to the free arrays. Use as a local instance. -/
@[reducible] def periodFreeArrayAction (d : ℕ) (A : Type u) :
    AddAction (Quadrant d) (FreeArray d A) where
  vadd a x :=
    ⟨forward a x.val, (periodGroup_eq_bot_iff _).mp
      ((periodGroup_forward x.val a).trans ((periodGroup_eq_bot_iff _).mpr x.property))⟩
  zero_vadd x := Subtype.ext (quadrantForward_zero x.val)
  add_vadd a b x := Subtype.ext (quadrantForward_add a b x.val).symm

theorem periodFreeArrayAction_measurable {d : ℕ} {A : Type u} [MeasurableSpace A]
    (a : Quadrant d) :
    @Measurable (FreeArray d A) (FreeArray d A) _ _
      (fun x => @VAdd.vadd (Quadrant d) (FreeArray d A) (periodFreeArrayAction d A).toVAdd a x) :=
  ((measurable_quadrantForward a).comp measurable_subtype_coe).subtype_mk

theorem periodFreeArrayAction_free {d : ℕ} {A : Type u} (x : FreeArray d A) :
    Function.Injective
      (fun a : Quadrant d => @VAdd.vadd (Quadrant d) (FreeArray d A)
        (periodFreeArrayAction d A).toVAdd a x) :=
  fun _ _ h => x.property (congrArg Subtype.val h)

theorem measurableSet_hasFreeTranslates {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : Quadrant d → A | HasFreeTranslates x} := by
  simpa only [periodGroup_eq_bot_iff] using
    measurableSet_periodGroup_eq (A := A) (⊥ : AddSubgroup (Fin d → ℤ))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarks

-- BEGIN COMPLETE MODULE ComparisonProof.VerticalCode
section
                                     
                                      
                                 
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def binaryVerticalTracks {d : ℕ} (word : ℕ → Bool) (x : Quadrant d → Bool)
    (u : Quadrant (d + 1)) : Bool × Bool := (x (frontSite u), word (lastSite u))

theorem binaryVerticalTracks_crops {d : ℕ} {word : ℕ → Bool} (hw : SeparatingWord word)
    {x y : Quadrant d → Bool} {a b : Quadrant (d + 1)}
    (h : forward a (binaryVerticalTracks word x) = forward b (binaryVerticalTracks word y)) :
    lastSite a = lastSite b ∧ forward (frontSite a) x = forward (frontSite b) y := by
  have lastSame : lastSite a = lastSite b := by
    by_contra hn
    obtain ⟨n, _, nh⟩ := hw _ _ 1 hn (by simp) 0
    have e := congrArg Prod.snd (congrFun h (joinSite 0 n))
    apply nh
    simpa [forward, binaryVerticalTracks, Nat.add_comm] using e
  refine ⟨lastSame, funext fun u => ?_⟩
  have e := congrArg Prod.fst (congrFun h (joinSite u 0))
  simpa only [forward, binaryVerticalTracks, frontSite_add, frontSite_joinSite] using e

theorem binaryVerticalTracks_strong {d : ℕ} (hd : 2 ≤ d) {word : ℕ → Bool}
    (hw : SeparatingWord word) {x : Quadrant d → Bool} (hx : HasStrongResidualDisagreements x) :
    HasStrongResidualDisagreements (binaryVerticalTracks word x) := by
  intro L hL h hh
  let a := positivePart h
  let b := positivePart (-h)
  by_cases last : h (Fin.last d) = 0
  · let v := frontNormal h
    have hne : v ≠ 0 := by
      intro hz
      apply hh
      funext i
      induction i using Fin.lastCases with
      | last => exact last
      | cast i => exact congrFun hz i
    obtain ⟨m, hm⟩ := tiltedLevel_lifts hd hx L hL v hne
    refine ⟨m, fun N => ?_⟩
    obtain ⟨u, hu, lvl, diseq⟩ := hm N
    refine ⟨u, hu, lvl, ?_⟩
    change binaryVerticalTracks word x (u + a) ≠ binaryVerticalTracks word x (u + b)
    intro eq
    have he := congrArg Prod.fst eq
    exact diseq he
  · have hn : lastSite a ≠ lastSite b := by
      intro he
      have diff := congrFun (positivePart_sub_negativePart h) (Fin.last d)
      apply last
      change a (Fin.last d) = b (Fin.last d) at he
      change (a (Fin.last d) : ℤ) - (b (Fin.last d) : ℤ) = h (Fin.last d) at diff
      omega
    obtain ⟨p, hp, hp0⟩ := twoSidedNormal_positive_ray hL
    have hp' : 0 < lastSite p := hp (Fin.last d)
    refine ⟨0, fun N => ?_⟩
    obtain ⟨n, hn', hdifferent⟩ := hw (lastSite a) (lastSite b) (lastSite p) hn hp' N
    refine ⟨n • p, fun i => ?_, normalValue_rayZero L hp0 n, ?_⟩
    · simpa only [zero_add] using rayDepth hp hn' (0 : Quadrant (d + 1)) i
    · change binaryVerticalTracks word x (n • p + a) ≠ binaryVerticalTracks word x (n • p + b)
      intro eq
      have e := congrArg Prod.snd eq
      exact hdifferent (by simpa [binaryVerticalTracks, lastSite, add_comm] using e)

theorem strongBinary_hasInfiniteTail {d : ℕ} (hd : 2 ≤ d) (x : StrongResidualArray d) :
    (tailOrbitLimit x.val).Infinite := by
  intro hfin
  let i : Fin d := ⟨0, by omega⟩
  let v := axisSite i ((tailOrbitLimit x.val).ncard.factorial)
  let U := {z : Quadrant d → Bool | z 0 ≠ z v}
  have changeU : U =
      ({z : Quadrant d → Bool | z 0 = true} ∩ {z | z v = false}) ∪
      ({z : Quadrant d → Bool | z 0 = false} ∩ {z | z v = true}) := by
    ext z
    change (z 0 ≠ z v) ↔ _
    cases e₁ : z 0 <;> cases e₂ : z v <;> simp [e₁, e₂]
  have hU : IsClopen U := by
    rw [changeU]
    exact ((probeEq_isClopen (continuous_apply 0) true).inter
      (probeEq_isClopen (continuous_apply v) false)).union
      ((probeEq_isClopen (continuous_apply 0) false).inter
        (probeEq_isClopen (continuous_apply v) true))
  have empty : ¬ (tailOrbitLimit x.val ∩ U).Nonempty := by
    rintro ⟨z, hz, hbad⟩
    have eq := congrFun (forward_axis_factorial_fixes_tailOrbit x.val hfin i hz) 0
    exact hbad (by simpa [forward, v] using eq.symm)
  have missing := mt (tailOrbitLimit_hits_iff_cofinal x.val hU).mpr empty
  have free := strongResidual_free hd x.property
  apply missing
  have hn : natLattice v ≠ 0 := by
    intro he
    exact axisSite_ne_zero i (Nat.factorial_ne_zero _) (natLattice_injective d he)
  intro N
  obtain ⟨u, hu, he⟩ := isCofinal_disagrees_of_free free hn N
  refine ⟨u, hu, ?_⟩
  change x.val (u + positivePart (natLattice v)) ≠ x.val (u + positivePart (-natLattice v)) at he
  have plus : positivePart (natLattice v) = v := by funext i; simp [positivePart, natLattice]
  have minus : positivePart (-natLattice v) = 0 := by funext i; simp [positivePart, natLattice]
  rw [plus, minus, add_zero] at he
  change x.val (0 + u) ≠ x.val (v + u)
  simpa only [zero_add, add_comm v u] using he.symm

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.VerticalCode

-- BEGIN COMPLETE MODULE ComparisonProof.PolygonClockGeometry
section
                                   

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def polygonScale (r : ℕ) : ℤ := 2 * (r + 2 : ℕ)

def polygonWeight {r : ℕ} (a : Fin (r + 1)) (i : Fin (r + 2)) : ℤ :=
  ((i.val : ℤ) - a.val) * ((i.val : ℤ) - a.val - 1)

def polygonIndicator {d : ℕ} (j i : Fin d) : ℤ :=
  if i = j then 1 else 0

def polygonCoefficient {r : ℕ} (a : Fin (r + 1)) (j : Fin r) (i : Fin (r + 2)) : ℤ :=
  polygonScale r * polygonWeight a i + polygonIndicator j.succ.succ i -
    ((a.val : ℤ) + 1 - i.val) * polygonIndicator j.succ.succ a.castSucc -
    ((i.val : ℤ) - a.val) * polygonIndicator j.succ.succ a.succ

theorem polygonCoefficient_left {r : ℕ} (a : Fin (r + 1)) (j : Fin r) :
    polygonCoefficient a j a.castSucc = 0 := by
  unfold polygonCoefficient polygonWeight
  simp

theorem polygonCoefficient_right {r : ℕ} (a : Fin (r + 1)) (j : Fin r) :
    polygonCoefficient a j a.succ = 0 := by
  unfold polygonCoefficient polygonWeight
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem polygonCoefficient_positive {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (i : Fin (r + 2)) (hiL : i ≠ a.castSucc) (hiR : i ≠ a.succ) :
    0 < polygonCoefficient a j i := by
  have hL : i.val ≠ a.val := fun eq => hiL (Fin.ext eq)
  have hR : i.val ≠ a.val + 1 := fun eq => hiR (Fin.ext eq)
  have hW : 0 < polygonWeight a i := by
    unfold polygonWeight
    by_cases h : i.val < a.val
    · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · exact mul_pos (by omega) (by omega)
  have hS : 0 < polygonScale r := by unfold polygonScale; positivity
  have hsized := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ polygonWeight a i by omega) hS.le
  have hIndicator (k : Fin (r + 2)) : 0 ≤ polygonIndicator j.succ.succ k := by
    unfold polygonIndicator
    split <;> omega
  have hLeft : ((a.val : ℤ) + 1 - i.val) * polygonIndicator j.succ.succ a.castSucc ≤ (r : ℤ) + 1 := by
    unfold polygonIndicator
    split <;> simp only [mul_one, mul_zero] <;> omega
  have hRight : ((i.val : ℤ) - a.val) * polygonIndicator j.succ.succ a.succ ≤ (r : ℤ) + 1 := by
    unfold polygonIndicator
    split <;> simp only [mul_one, mul_zero] <;> omega
  unfold polygonCoefficient
  have hi0 := hIndicator i
  rw [mul_one] at hsized
  have hScale : polygonScale r = 2 * ((r : ℤ) + 2) := by simp [polygonScale]
  have hScaleBound : 2 * ((r : ℤ) + 2) ≤ polygonScale r * polygonWeight a i := by rw [← hScale]; exact hsized
  omega

theorem polygonCoefficient_nonneg {r : ℕ} (a : Fin (r + 1)) (j : Fin r) (i : Fin (r + 2)) :
    0 ≤ polygonCoefficient a j i := by
  by_cases h : i = a.castSucc
  · rw [h, polygonCoefficient_left]
  · by_cases h' : i = a.succ
    · rw [h', polygonCoefficient_right]
    · exact (polygonCoefficient_positive a j i h h').le

def polygonMoment {d : ℕ} (k : ℕ) (x : SiteLattice d) : ℤ :=
  ∑ i, (i.val : ℤ) ^ k * x i

theorem polygonMoment_zero {d : ℕ} (k : ℕ) : polygonMoment k (0 : SiteLattice d) = 0 := by
  simp [polygonMoment]

theorem polygonMoment_add {d : ℕ} (k : ℕ) (x y : SiteLattice d) :
    polygonMoment k (x + y) = polygonMoment k x + polygonMoment k y := by
  simp [polygonMoment, mul_add, Finset.sum_add_distrib]

theorem polygonMoment_zsmul {d : ℕ} (k : ℕ) (c : ℤ) (x : SiteLattice d) :
    polygonMoment k (c • x) = c * polygonMoment k x := by
  unfold polygonMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (i.val : ℤ) ^ k * (c * x i) = c * ((i.val : ℤ) ^ k * x i)
  ring

def polygonExtend {r : ℕ} (x : SiteLattice r) : SiteLattice (r + 2) :=
  let a := ∑ j : Fin r, ((j.val : ℤ) + 2) * x j
  let b := ∑ j : Fin r, x j
  Fin.cases (a - b) (Fin.cases (-a) x)

theorem polygonExtend_zero {r : ℕ} : polygonExtend (0 : SiteLattice r) = 0 := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · change (∑ j : Fin r, ((j.val : ℤ) + 2) * (0 : ℤ)) - (∑ _j : Fin r, (0 : ℤ)) = 0
    simp
  · change -(∑ j : Fin r, ((j.val : ℤ) + 2) * (0 : ℤ)) = 0
    simp
  · rfl

theorem polygonExtend_add {r : ℕ} (x y : SiteLattice r) :
    polygonExtend (x + y) = polygonExtend x + polygonExtend y := by
  have h₁ : (∑ j : Fin r, ((j.val : ℤ) + 2) * (x + y) j) =
      (∑ j : Fin r, ((j.val : ℤ) + 2) * x j) + (∑ j : Fin r, ((j.val : ℤ) + 2) * y j) := by
    simp [mul_add, Finset.sum_add_distrib]
  have h₀ : (∑ j : Fin r, (x + y) j) = (∑ j : Fin r, x j) + (∑ j : Fin r, y j) := by
    simp [Finset.sum_add_distrib]
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · simp only [polygonExtend, Fin.cases_zero, Pi.add_apply] at ⊢
    simp only [Pi.add_apply] at h₁ h₀
    rw [h₁, h₀]
    ring
  · change -(∑ j : Fin r, ((j.val : ℤ) + 2) * (x + y) j) =
      -(∑ j : Fin r, ((j.val : ℤ) + 2) * x j) + -(∑ j : Fin r, ((j.val : ℤ) + 2) * y j)
    rw [h₁]
    ring
  · rfl
theorem polygonMoment_extend_zero {r : ℕ} (x : SiteLattice r) :
    polygonMoment 0 (polygonExtend x) = 0 := by
  simp only [polygonMoment, pow_zero, one_mul, Fin.sum_univ_succ, polygonExtend,
    Fin.cases_zero, Fin.cases_succ]
  ring

theorem polygonMoment_extend_one {r : ℕ} (x : SiteLattice r) :
    polygonMoment 1 (polygonExtend x) = 0 := by
  unfold polygonMoment
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [pow_one, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ,
    Nat.cast_add, Nat.cast_one, one_mul, polygonExtend, Fin.cases_succ, Fin.cases_zero]
  have h : (∑ i : Fin r, ((i.val : ℤ) + 1 + 1) * x i) =
      ∑ i : Fin r, ((i.val : ℤ) + 2) * x i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring

theorem polygonMoment_extend_two {r : ℕ} (x : SiteLattice r) :
    polygonMoment 2 (polygonExtend x) =
      ∑ i : Fin r, (((i.val : ℤ) + 2) * ((i.val : ℤ) + 1)) * x i := by
  unfold polygonMoment
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul,
    zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one, one_pow, one_mul,
    polygonExtend, Fin.cases_succ, Fin.cases_zero]
  rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem polygonIndicator_sum {d : ℕ} (k : Fin d) (x : SiteLattice d) :
    ∑ i, polygonIndicator k i * x i = x k := by
  simp [polygonIndicator, ite_mul]

def polygonForm {r : ℕ} (a : Fin (r + 1)) (j : Fin r) (x : SiteLattice (r + 2)) : ℤ :=
  NormalValue (polygonCoefficient a j) x

theorem polygonForm_on_moments {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (x : SiteLattice (r + 2)) (h0 : polygonMoment 0 x = 0) (h1 : polygonMoment 1 x = 0) :
    polygonForm a j x = polygonScale r * polygonMoment 2 x + x j.succ.succ := by
  have h0' : ∑ i, x i = 0 := by simpa [polygonMoment] using h0
  have h1' : ∑ i, (i.val : ℤ) * x i = 0 := by simpa [polygonMoment] using h1
  have hcoeff (i : Fin (r + 2)) :
      polygonCoefficient a j i * x i =
        polygonScale r * ((i.val : ℤ)^2 * x i) + polygonIndicator j.succ.succ i * x i
        + (polygonScale r * ((a.val : ℤ)^2 + a.val)
          - ((a.val : ℤ) + 1) * polygonIndicator j.succ.succ a.castSucc
          + (a.val : ℤ) * polygonIndicator j.succ.succ a.succ) * x i
        + (-polygonScale r * (2 * (a.val : ℤ) + 1)
          + polygonIndicator j.succ.succ a.castSucc
          - polygonIndicator j.succ.succ a.succ) * ((i.val : ℤ) * x i) := by
    unfold polygonCoefficient polygonWeight
    ring
  unfold polygonForm NormalValue
  simp only [hcoeff, Finset.sum_add_distrib, ← Finset.mul_sum, polygonIndicator_sum,
    h0', h1', mul_zero, add_zero, polygonMoment]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PolygonClockGeometry

-- BEGIN COMPLETE MODULE ComparisonProof.PolygonClockEmbed
section
                                           

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def polygonMass {r : ℕ} (x : SiteLattice r) : ℤ :=
  ∑ i : Fin r, (((i.val : ℤ) + 2) * ((i.val : ℤ) + 1)) * x i

def polygonUnit (r : ℕ) : SiteLattice r := fun _ => 1

def polygonDenom (r : ℕ) : ℤ := 1 + polygonScale r * polygonMass (polygonUnit r)

theorem polygonDenom_positive (r : ℕ) : 0 < polygonDenom r := by
  have h : 0 ≤ polygonMass (polygonUnit r) := by
    unfold polygonMass polygonUnit
    exact Finset.sum_nonneg fun i _ => by positivity
  have hscale : 0 ≤ polygonScale r := by unfold polygonScale; positivity
  unfold polygonDenom
  have := mul_nonneg hscale h
  omega

def polygonInput {r : ℕ} (x : SiteLattice r) : SiteLattice r :=
  polygonDenom r • x - (polygonScale r * polygonMass x) • polygonUnit r

def polygonEmbedding (r : ℕ) : SiteLattice r →+ SiteLattice (r + 2) where
  toFun x := polygonExtend (polygonInput x)
  map_zero' := by simp [polygonInput, polygonMass, polygonExtend_zero]
  map_add' x y := by
    rw [← polygonExtend_add]
    congr 1
    funext j
    have h : polygonMass (x + y) = polygonMass x + polygonMass y := by
      simp [polygonMass, mul_add, Finset.sum_add_distrib]
    change polygonDenom r * (x j + y j) - (polygonScale r * polygonMass (x + y)) * 1 =
      (polygonDenom r * x j - (polygonScale r * polygonMass x) * 1) +
      (polygonDenom r * y j - (polygonScale r * polygonMass y) * 1)
    rw [h]
    ring

theorem polygonEmbedding_moment_zero {r : ℕ} (x : SiteLattice r) :
    polygonMoment 0 (polygonEmbedding r x) = 0 :=
  polygonMoment_extend_zero (polygonInput x)

theorem polygonEmbedding_moment_one {r : ℕ} (x : SiteLattice r) :
    polygonMoment 1 (polygonEmbedding r x) = 0 :=
  polygonMoment_extend_one (polygonInput x)

theorem polygonForm_embedding {r : ℕ} (a : Fin (r + 1)) (j : Fin r) (x : SiteLattice r) :
    polygonForm a j (polygonEmbedding r x) = polygonDenom r * x j := by
  rw [polygonForm_on_moments a j _ (polygonEmbedding_moment_zero x)
    (polygonEmbedding_moment_one x)]
  change polygonScale r * polygonMoment 2 (polygonExtend (polygonInput x)) +
    polygonInput x j = _
  rw [polygonMoment_extend_two]
  change polygonScale r * polygonMass (polygonInput x) + polygonInput x j = _
  have hw (a b : ℤ) (y z : SiteLattice r) :
      polygonMass (a • y - b • z) = a * polygonMass y - b * polygonMass z := by
    unfold polygonMass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (((i.val : ℤ) + 2) * ((i.val : ℤ) + 1)) * (a * y i - b * z i) = _
    ring
  unfold polygonInput
  rw [hw]
  change polygonScale r * (polygonDenom r * polygonMass x -
    polygonScale r * polygonMass x * polygonMass (polygonUnit r)) +
    (polygonDenom r * x j - polygonScale r * polygonMass x * 1) = _
  unfold polygonDenom
  ring

theorem polygonEmbedding_injective (r : ℕ) : Function.Injective (polygonEmbedding r) := by
  intro x y h
  funext j
  have he := congrArg (polygonForm (0 : Fin (r + 1)) j) h
  simp only [polygonForm_embedding] at he
  exact (mul_right_inj' (polygonDenom_positive r).ne').mp he

def polygonMin {r : ℕ} (j : Fin r) (x : SiteLattice (r + 2)) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty fun a => polygonForm a j x

theorem polygonMin_le {r : ℕ} (j : Fin r) (x : SiteLattice (r + 2)) (a : Fin (r + 1)) :
    polygonMin j x ≤ polygonForm a j x :=
  Finset.inf'_le _ (Finset.mem_univ a)

theorem le_polygonMin {r : ℕ} (j : Fin r) (x : SiteLattice (r + 2)) {n : ℤ}
    (h : ∀ a : Fin (r + 1), n ≤ polygonForm a j x) : n ≤ polygonMin j x :=
  Finset.le_inf' _ _ fun a _ => h a

theorem polygonForm_translation {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (x y : SiteLattice (r + 2)) (v : SiteLattice r) (hxy : x - y = polygonEmbedding r v) :
    polygonForm a j x = polygonForm a j y + polygonDenom r * v j := by
  have hx : x = y + polygonEmbedding r v := by rw [← hxy]; abel
  conv_lhs => rw [hx]
  unfold polygonForm
  rw [normalValue_add]
  change polygonForm a j y + polygonForm a j (polygonEmbedding r v) = _
  rw [polygonForm_embedding]
  rfl

theorem polygonMin_translation {r : ℕ} (j : Fin r)
    (x y : SiteLattice (r + 2)) (v : SiteLattice r) (hxy : x - y = polygonEmbedding r v) :
    polygonMin j x = polygonMin j y + polygonDenom r * v j := by
  apply le_antisymm
  · have hp : polygonMin j x - polygonDenom r * v j ≤ polygonMin j y := by
      apply le_polygonMin
      intro a
      have h := polygonMin_le j x a
      rw [polygonForm_translation a j x y v hxy] at h
      omega
    omega
  · apply le_polygonMin
    intro a
    rw [polygonForm_translation a j x y v hxy]
    exact add_le_add_left (polygonMin_le j y a) _

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PolygonClockEmbed

-- BEGIN COMPLETE MODULE ComparisonProof.PolygonClockTime
section
                                        

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def polygonTime {r : ℕ} (x : Quadrant (r + 2)) : Quadrant r :=
  fun j => (polygonMin j (natLattice x) / polygonDenom r).toNat

theorem polygonForm_nonnegative {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (x : Quadrant (r + 2)) : 0 ≤ polygonForm a j (natLattice x) := by
  unfold polygonForm NormalValue
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (polygonCoefficient_nonneg a j i) (Int.natCast_nonneg (x i))

theorem polygonMin_nonnegative {r : ℕ} (j : Fin r) (x : Quadrant (r + 2)) :
    0 ≤ polygonMin j (natLattice x) :=
  le_polygonMin _ _ fun a => polygonForm_nonnegative a j x

theorem polygonTime_integral {r : ℕ} (x : Quadrant (r + 2)) (j : Fin r) :
    natLattice (polygonTime x) j = polygonMin j (natLattice x) / polygonDenom r :=
  Int.toNat_of_nonneg (Int.ediv_nonneg (polygonMin_nonnegative j x) (polygonDenom_positive r).le)

theorem polygonTime_translates {r : ℕ} (a b : Quadrant (r + 2)) (v : SiteLattice r)
    (h : natLattice a - natLattice b = polygonEmbedding r v) :
    natLattice (polygonTime a) - natLattice (polygonTime b) = v := by
  funext j
  rw [Pi.sub_apply, polygonTime_integral, polygonTime_integral, polygonMin_translation j _ _ v h,
    Int.add_mul_ediv_left _ _ (polygonDenom_positive r).ne']
  omega

theorem polygonTime_grows {r : ℕ} (m : ℕ) :
    ∃ n : ℕ, ∀ x : Quadrant (r + 2), (∀ i, n ≤ x i) → ∀ j, m ≤ polygonTime x j := by
  let n := ((m : ℤ) * polygonDenom r).toNat
  refine ⟨n, fun x hx j => ?_⟩
  have hcast : (n : ℤ) = (m : ℤ) * polygonDenom r :=
    Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg m) (polygonDenom_positive r).le)
  have hMin : (n : ℤ) ≤ polygonMin j (natLattice x) := by
    apply le_polygonMin
    intro a
    have hIndex : ∃ i : Fin (r + 2), i ≠ a.castSucc ∧ i ≠ a.succ := by
      have hr := j.isLt
      by_cases h : a.val = 0
      · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
        all_goals
          intro e
          have ex := congrArg Fin.val e
          first | change 2 = a.val at ex | change 2 = a.val + 1 at ex
          omega
      · refine ⟨0, ?_, ?_⟩
        all_goals
          intro e
          have ex := congrArg Fin.val e
          first | change 0 = a.val at ex | change 0 = a.val + 1 at ex
          omega
    obtain ⟨i, hL, hR⟩ := hIndex
    have hCoeff := polygonCoefficient_positive a j i hL hR
    have h₁ : (n : ℤ) ≤ (x i : ℤ) := by exact_mod_cast hx i
    have h₂ : (x i : ℤ) ≤ polygonCoefficient a j i * (x i : ℤ) := by
      conv_lhs => rw [← one_mul (x i : ℤ)]
      exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have h₃ : polygonCoefficient a j i * (x i : ℤ) ≤ polygonForm a j (natLattice x) := by
      unfold polygonForm NormalValue
      exact Finset.single_le_sum
        (fun k _ => mul_nonneg (polygonCoefficient_nonneg a j k) (Int.natCast_nonneg (x k)))
        (Finset.mem_univ i)
    exact h₁.trans (h₂.trans h₃)
  rw [hcast] at hMin
  have hD := Int.le_ediv_of_mul_le (polygonDenom_positive r) hMin
  rw [← polygonTime_integral x j] at hD
  change (m : ℤ) ≤ (polygonTime x j : ℤ) at hD
  exact_mod_cast hD

theorem polygonForm_axis {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (i : Fin (r + 2)) (n : ℕ) :
    polygonForm a j (natLattice (axisSite i n)) = polygonCoefficient a j i * (n : ℤ) := by
  classical
  unfold polygonForm NormalValue
  rw [Finset.sum_eq_single i]
  · simp [axisSite, natLattice]
  · intro k _ hk
    simp [axisSite, natLattice, hk]
  · simp

def onAdjacentPair {r : ℕ} (a : Fin (r + 1)) (p : Quadrant (r + 2)) : Prop :=
  ∀ i, i ≠ a.castSucc → i ≠ a.succ → p i = 0

theorem polygonForm_vanishes_of_onAdjacentPair {r : ℕ}
    (a : Fin (r + 1)) (p : Quadrant (r + 2)) (h : onAdjacentPair a p) (j : Fin r) :
    polygonForm a j (natLattice p) = 0 := by
  unfold polygonForm NormalValue
  apply Finset.sum_eq_zero
  intro i _
  by_cases hl : i = a.castSucc
  · simp [hl, polygonCoefficient_left]
  · by_cases hr : i = a.succ
    · simp [hr, polygonCoefficient_right]
    · simp [natLattice, h i hl hr]

theorem polygonForm_ray {r : ℕ} (a : Fin (r + 1)) (j : Fin r)
    (x p : Quadrant (r + 2)) (n : ℕ) :
    polygonForm a j (natLattice (x + n • p)) =
      polygonForm a j (natLattice x) + (n : ℤ) * polygonForm a j (natLattice p) := by
  unfold polygonForm
  rw [natLattice_add, normalValue_add]
  congr 1
  have h : natLattice (n • p) = fun i => (n : ℤ) * natLattice p i := by
    funext i
    change ((n * p i : ℕ) : ℤ) = (n : ℤ) * (p i : ℤ)
    exact Nat.cast_mul n (p i)
  rw [h, normalValue_mul]

theorem polygonTime_stable {r : ℕ} (a : Fin (r + 1)) (p : Quadrant (r + 2))
    (hp : onAdjacentPair a p) (x : Quadrant (r + 2)) :
    ∃ (s : Quadrant r) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → polygonTime (x + n • p) = s := by
  let bounds (j : Fin r) : ℕ := (polygonForm a j (natLattice x)).toNat
  let n₀ := Finset.univ.sup bounds
  let minAt (j : Fin r) (n : ℕ) := polygonMin j (natLattice (x + n • p))
  have hmono (m n : ℕ) (hn : n₀ ≤ n) (j : Fin r) : minAt j m ≤ minAt j n := by
    have hfixed : ∀ k : ℕ, polygonForm a j (natLattice (x + k • p)) =
        polygonForm a j (natLattice x) := by
      intro k
      rw [polygonForm_ray, polygonForm_vanishes_of_onAdjacentPair a p hp, mul_zero, add_zero]
    apply le_polygonMin
    intro b
    by_cases h0 : polygonForm b j (natLattice p) = 0
    · have h := polygonMin_le j (natLattice (x + m • p)) b
      rw [polygonForm_ray, h0, mul_zero, add_zero] at h ⊢
      exact h
    · have hSlope : 1 ≤ polygonForm b j (natLattice p) := by
        have := polygonForm_nonnegative b j p
        omega
      have hBound : bounds j ≤ n₀ := Finset.le_sup (f := bounds) (Finset.mem_univ j)
      have hHeight : polygonForm a j (natLattice x) ≤ (n : ℤ) := by
        have hcast : (bounds j : ℤ) = polygonForm a j (natLattice x) :=
          Int.toNat_of_nonneg (polygonForm_nonnegative a j x)
        rw [← hcast]
        exact_mod_cast hBound.trans hn
      have hB := polygonMin_le j (natLattice (x + m • p)) a
      rw [hfixed] at hB
      rw [polygonForm_ray]
      have hProd : (n : ℤ) ≤ (n : ℤ) * polygonForm b j (natLattice p) := by
        conv_lhs => rw [← mul_one (n : ℤ)]
        exact mul_le_mul_of_nonneg_left hSlope (Int.natCast_nonneg n)
      have hBase := polygonForm_nonnegative b j x
      change minAt j m ≤ _
      change minAt j m ≤ _ at hB
      omega
  refine ⟨polygonTime (x + n₀ • p), n₀, fun n hn => ?_⟩
  funext j
  have eq : minAt j n = minAt j n₀ := le_antisymm (hmono n n₀ le_rfl j) (hmono n₀ n hn j)
  exact congrArg (fun z : ℤ => (z / polygonDenom r).toNat) eq

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PolygonClockTime

-- BEGIN COMPLETE MODULE ComparisonProof.PolygonClockExistence
section
                                       

set_option autoImplicit false
set_option maxHeartbeats 700000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem polygonRay_escapes {r : ℕ} {p : Quadrant (r + 2)}
    (hp : p ≠ 0) (k : ℤ) (hk : k ≠ 0) :
    k • natLattice p ∉ (polygonEmbedding r).range := by
  intro h
  obtain ⟨v, hv⟩ := h
  have hpos : ∃ i, 0 < p i := by
    by_contra! h
    apply hp
    funext i
    exact Nat.le_zero.mp (h i)
  obtain ⟨i, hi⟩ := hpos
  have hsum : 0 < polygonMoment 0 (natLattice p) := by
    have h : (p i : ℤ) ≤ ∑ j, (p j : ℤ) :=
      Finset.single_le_sum (fun j _ => Int.natCast_nonneg (p j)) (Finset.mem_univ i)
    have hpos' : (0 : ℤ) < (p i : ℤ) := by exact_mod_cast hi
    simpa only [polygonMoment, pow_zero, one_mul, natLattice] using hpos'.trans_le h
  have hz := polygonEmbedding_moment_zero v
  rw [hv, polygonMoment_zsmul] at hz
  exact (mul_ne_zero hk hsum.ne') hz

theorem axis_onAdjacentPair {r : ℕ} (a : Fin (r + 1)) (i : Fin (r + 2))
    (hi : i = a.castSucc ∨ i = a.succ) (n : ℕ) : onAdjacentPair a (axisSite i n) := by
  intro j hjL hjR
  have hji : j ≠ i := by
    rcases hi with hi | hi <;> intro e <;> subst i
    · exact hjL e
    · exact hjR e
  simp [axisSite, hji]

theorem exists_adjacentPair_contains {r : ℕ} (i : Fin (r + 2)) :
    ∃ a : Fin (r + 1), i = a.castSucc ∨ i = a.succ := by
  by_cases h : i.val = 0
  · exact ⟨0, Or.inl (Fin.ext h)⟩
  · let a : Fin (r + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    exact ⟨a, Or.inr (Fin.ext (show i.val = i.val - 1 + 1 by omega))⟩

theorem exists_adjacentPair_opposite {r : ℕ} {L : Fin (r + 2) → ℤ}
    (hL : TwoSidedNormal L) (hzero : ∀ i, L i ≠ 0) :
    ∃ a : Fin (r + 1), (0 < L a.castSucc ∧ L a.succ < 0) ∨
      (L a.castSucc < 0 ∧ 0 < L a.succ) := by
  by_contra h
  have hstep (a : Fin (r + 1)) : 0 < L a.castSucc ↔ 0 < L a.succ := by
    have hz₁ := hzero a.castSucc
    have hz₂ := hzero a.succ
    by_cases hl : 0 < L a.castSucc <;> by_cases hr : 0 < L a.succ
    · exact iff_of_true hl hr
    · exfalso
      exact h ⟨a, Or.inl ⟨hl, by omega⟩⟩
    · exfalso
      exact h ⟨a, Or.inr ⟨by omega, hr⟩⟩
    · exact iff_of_false hl hr
  have hAll (n : ℕ) (hn : n < r + 2) : 0 < L (⟨n, hn⟩ : Fin (r + 2)) ↔ 0 < L 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let a : Fin (r + 1) := ⟨n, by omega⟩
      exact (hstep a).symm.trans (ih (by omega))
  obtain ⟨i, hi⟩ := hL.1
  obtain ⟨j, hj⟩ := hL.2
  exact (not_lt_of_ge hj.le) ((hAll j.val j.isLt).mpr ((hAll i.val i.isLt).mp hi))

theorem normalValue_axisSite {d : ℕ} (L : Fin d → ℤ) (i : Fin d) (n : ℕ) :
    NormalValue L (natLattice (axisSite i n)) = L i * (n : ℤ) := by
  classical
  unfold NormalValue
  rw [Finset.sum_eq_single i]
  · simp [axisSite, natLattice]
  · intro j _ hj
    simp [axisSite, natLattice, hj]
  · simp

theorem exists_polygon_level_ray {r : ℕ} {L : Fin (r + 2) → ℤ} (hL : TwoSidedNormal L) :
    ∃ (a : Fin (r + 1)) (p : Quadrant (r + 2)),
      onAdjacentPair a p ∧ NormalValue L (natLattice p) = 0 ∧ p ≠ 0 := by
  by_cases h : ∃ i, L i = 0
  · obtain ⟨i, hi⟩ := h
    obtain ⟨a, ha⟩ := exists_adjacentPair_contains i
    refine ⟨a, axisSite i 1, axis_onAdjacentPair a i ha 1, ?_, axisSite_ne_zero i one_ne_zero⟩
    rw [normalValue_axisSite, hi, zero_mul]
  have hzero : ∀ i, L i ≠ 0 := fun i hi => h ⟨i, hi⟩
  obtain ⟨a, ha⟩ := exists_adjacentPair_opposite hL hzero
  let l := a.castSucc
  let t := a.succ
  have hlt : l ≠ t := fun e => by
    have he := congrArg Fin.val e
    change a.val = a.val + 1 at he
    omega
  let p := axisSite l (L t).natAbs + axisSite t (L l).natAbs
  refine ⟨a, p, ?_, ?_, ?_⟩
  · intro i h₁ h₂
    simp [p, l, t, axisSite, h₁, h₂]
  · rw [show p = axisSite l (L t).natAbs + axisSite t (L l).natAbs from rfl,
      natLattice_add, normalValue_add, normalValue_axisSite, normalValue_axisSite]
    change (0 < L l ∧ L t < 0) ∨ (L l < 0 ∧ 0 < L t) at ha
    rcases ha with hl | hl
    · rw [Int.ofNat_natAbs_of_nonpos hl.2.le, Int.natAbs_of_nonneg hl.1.le]
      ring
    · rw [Int.natAbs_of_nonneg hl.2.le, Int.ofNat_natAbs_of_nonpos hl.1.le]
      ring
  · intro e
    have h0 := congrFun e l
    have hp : p l = (L t).natAbs := by simp [p, axisSite, hlt]
    change p l = 0 at h0
    exact hzero t (Int.natAbs_eq_zero.mp (hp.symm.trans h0))

theorem polygonAxisLiesOnFirst {r : ℕ} :
    onAdjacentPair (0 : Fin (r + 1)) (axisSite (0 : Fin (r + 2)) 1) :=
  axis_onAdjacentPair 0 0 (Or.inl rfl) 1

theorem polygonTime_axis_zero {r : ℕ} (n : ℕ) :
    polygonTime (n • axisSite (0 : Fin (r + 2)) 1) = 0 := by
  funext j
  have hm : polygonMin j (natLattice (n • axisSite (0 : Fin (r + 2)) 1)) = 0 := by
    apply le_antisymm _ (polygonMin_nonnegative _ _)
    have h := polygonMin_le j (natLattice (n • axisSite (0 : Fin (r + 2)) 1)) 0
    have hz : polygonForm 0 j (natLattice (n • axisSite (0 : Fin (r + 2)) 1)) = 0 := by
      rw [← zero_add (n • axisSite (0 : Fin (r + 2)) 1), polygonForm_ray,
        polygonForm_vanishes_of_onAdjacentPair _ _ polygonAxisLiesOnFirst, mul_zero, add_zero]
      unfold polygonForm NormalValue natLattice
      simp
    exact h.trans_eq hz
  change (polygonMin j (natLattice (n • axisSite (0 : Fin (r + 2)) 1)) / polygonDenom r).toNat = 0
  rw [hm, Int.zero_ediv]
  rfl

/-- Integral clocks from the adjacent faces of a finite parabola. -/
noncomputable def concretePolygonClock (r : ℕ) : PolygonClock r where
  embed := polygonEmbedding r
  embed_injective := polygonEmbedding_injective r
  time := polygonTime
  translate := polygonTime_translates
  grows := polygonTime_grows
  axis := 0
  axis_escape := polygonRay_escapes (axisSite_ne_zero 0 one_ne_zero)
  axis_stable := polygonTime_stable 0 _ polygonAxisLiesOnFirst
  axis_zero := polygonTime_axis_zero
  positive_escape L hL := by
    obtain ⟨p, hp, hpL⟩ := twoSidedNormal_positive_ray hL
    have hne : p ≠ 0 := fun e => by simpa only [e, Pi.zero_apply, lt_self_iff_false] using hp 0
    exact ⟨p, hp, hpL, polygonRay_escapes hne⟩
  level_stable L hL := by
    obtain ⟨a, p, hp, hL, hne⟩ := exists_polygon_level_ray hL
    exact ⟨p, hL, polygonRay_escapes hne, polygonTime_stable a p hp⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PolygonClockExistence

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsRational
section
                                   
                                      
                                              
                                         
                                         

set_option autoImplicit false

open scoped BigOperators DirectSum

namespace HypersmoothCounterexamples.Comparisons

def rationalSite {d : ℕ} (x : Fin d → ℤ) : Fin d → ℚ := fun i => x i

@[simp] theorem rationalSite_zero {d : ℕ} :
    rationalSite (0 : Fin d → ℤ) = 0 := by
  funext i
  simp [rationalSite]

theorem rationalSite_injective (d : ℕ) : Function.Injective (@rationalSite d) := by
  intro x y h
  funext i
  have hi : (x i : ℚ) = (y i : ℚ) := congrFun h i
  exact_mod_cast hi

@[simp] theorem rationalSite_nat_smul {d : ℕ} (N : ℕ) (z : Fin d → ℤ) :
    rationalSite (N • z) = (N : ℚ) • rationalSite z := by
  funext i
  change ((N • z i : ℤ) : ℚ) = (N : ℚ) * (z i : ℚ)
  simp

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

noncomputable def rationalExtend {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ)) :
    (Fin d → ℚ) →ₗ[ℚ] (Fin r → ℚ) where
  toFun x i := ∑ j, x j * (f (Pi.single j (1 : ℤ)) i : ℚ)
  map_add' x y := by
    funext i
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [Finset.mul_sum, mul_assoc]

theorem rationalExtend_rationalSite {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ))
    (z : Fin d → ℤ) :
    rationalExtend f (rationalSite z) = rationalSite (f z) := by
  classical
  have hsum : f z = ∑ j : Fin d, z j • f (Pi.single j (1 : ℤ)) := by
    calc
      f z = f (∑ j : Fin d, Pi.single j (z j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← map_zsmul]
        congr 1
        funext k
        by_cases h : k = j <;> simp [Pi.single_apply, h]
  funext i
  change (∑ j : Fin d, (z j : ℚ) * (f (Pi.single j (1 : ℤ)) i : ℚ)) = (f z i : ℚ)
  rw [hsum]
  simp [Finset.sum_apply, zsmul_eq_mul]

theorem rationalExtend_surjective {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ))
    (hf : Function.Surjective f) : Function.Surjective (rationalExtend f) := by
  intro y
  obtain ⟨N, hN, z, hz⟩ := exists_clearRationalSite y
  obtain ⟨w, hw⟩ := hf z
  refine ⟨(N : ℚ)⁻¹ • rationalSite w, ?_⟩
  rw [map_smul, rationalExtend_rationalSite, hw, ← hz, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast hN.ne'

/-- The finite torsion factor and the free integral coordinates of a period quotient. -/
structure PeriodLatticeModel (D r : ℕ) (P : AddSubgroup (Fin D → ℤ)) where
  Torsion : Type
  [group : AddCommGroup Torsion]
  [finite : Finite Torsion]
  map : (Fin D → ℤ) →+ (Fin r → ℤ) × Torsion
  surjective : Function.Surjective map
  mem_ker : ∀ z, map z = 0 ↔ z ∈ P

attribute [instance] PeriodLatticeModel.group PeriodLatticeModel.finite

theorem periodLattice_rank_eq {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : periodQuotientRank D P = r := by
  let f : (Fin D → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨w, hw⟩ := L.surjective (z, 0)
    exact ⟨w, congrArg Prod.fst hw⟩
  let W := Submodule.span ℚ (rationalSite '' (P : Set (Fin D → ℤ)))
  have hk : LinearMap.ker (rationalExtend f) = W := by
    apply le_antisymm
    · intro x hx
      obtain ⟨N, hN, z, hNz⟩ := exists_clearRationalSite x
      have hz : f z = 0 := by
        apply rationalSite_injective r
        rw [← rationalExtend_rationalSite, ← hNz, map_smul, rationalSite_zero]
        exact smul_eq_zero_of_right _ (LinearMap.mem_ker.mp hx)
      letI : Fintype L.Torsion := Fintype.ofFinite _
      let M := Fintype.card L.Torsion
      have hM : 0 < M := Fintype.card_pos
      have hMz : M • z ∈ P := by
        apply (L.mem_ker _).mp
        rw [map_nsmul]
        exact Prod.ext (by change M • f z = 0; simp [hz]) card_nsmul_eq_zero
      have hmem : rationalSite (M • z) ∈ W := Submodule.subset_span ⟨M • z, hMz, rfl⟩
      rw [rationalSite_nat_smul, ← hNz, smul_smul] at hmem
      have hnz : (M : ℚ) * (N : ℚ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hM.ne') (by exact_mod_cast hN.ne')
      have hinv := W.smul_mem (((M : ℚ) * (N : ℚ))⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hinv
    · apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [rationalExtend_rationalSite]
      have hfz : f z = 0 := congrArg Prod.fst ((L.mem_ker z).mpr hz)
      rw [hfz, rationalSite_zero]
  change Module.finrank ℚ ((Fin D → ℚ) ⧸ W) = r
  rw [← hk, (LinearMap.quotKerEquivOfSurjective _
    (rationalExtend_surjective f hsurj)).finrank_eq, Module.finrank_fin_fun]

theorem exists_periodLatticeModel (D : ℕ) (P : AddSubgroup (Fin D → ℤ)) :
    Nonempty (PeriodLatticeModel D (periodQuotientRank D P) P) := by
  classical
  let U := P.toIntSubmodule
  let G := (Fin D → ℤ) ⧸ U
  letI : Module.Finite ℤ (Fin D → ℤ) := Module.Finite.of_basis (Pi.basisFun ℤ (Fin D))
  letI : Module.Finite ℤ G := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
  haveI : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨r, ι, hι, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let F := ⨁ i : ι, ZMod (p i ^ e i)
  letI (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  haveI : Finite F := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let split : G ≃+ (Fin r → ℤ) × F :=
    iso.trans (Finsupp.addEquivFunOnFinite.prodCongr (AddEquiv.refl _))
  let L : PeriodLatticeModel D r P := {
    Torsion := F
    map := split.toAddMonoidHom.comp U.mkQ.toAddMonoidHom
    surjective := split.surjective.comp U.mkQ_surjective
    mem_ker := fun z => by
      change split (U.mkQ z) = 0 ↔ z ∈ P
      rw [← split.map_zero, split.injective.eq_iff, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rfl }
  rw [periodLattice_rank_eq L]
  exact ⟨L⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsRational

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsCrop
section
                                   
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def periodDiagonal (d n : ℕ) : Quadrant d := fun _ => n

theorem quadrant_add_sub_of_le {d : ℕ} {a b : Quadrant d} (h : a ≤ b) :
    a + (b - a) = b := by
  funext i
  exact Nat.add_sub_of_le (h i)

theorem periodDiagonal_monotone (d : ℕ) : Monotone (periodDiagonal d) :=
  fun _ _ h _ => h

/-- Equal difference and enough padding convert a witnessing crop into any chosen pair. -/
theorem period_crop_eventually {d : ℕ} {A : Type u} {x : Quadrant d → A} {a b : Quadrant d}
    (h : cropDifference a b ∈ periodGroup x) :
    ∃ n : ℕ, ∀ m ≥ n,
      forward (a + periodDiagonal d m) x = forward (b + periodDiagonal d m) x := by
  obtain ⟨p, q, hpq, hh⟩ := h
  obtain ⟨N, hp⟩ := exists_diagonal_bound p
  refine ⟨N, fun m hm => ?_⟩
  let c := periodDiagonal d m
  have hle : p ≤ a + c := fun i => by
    change p i ≤ a i + m
    have := hp i
    omega
  let v := (a + c) - p
  have hav : p + v = a + c := quadrant_add_sub_of_le hle
  have hab : a + q = p + b := (signedCrop_eq_iff_add a b p q).mp hh.symm
  have hbv : q + v = b + c := by
    apply add_left_cancel (a := p)
    calc
      p + (q + v) = p + v + q := by abel
      _ = a + c + q := by rw [hav]
      _ = (a + q) + c := by abel
      _ = p + (b + c) := by rw [hab, add_assoc]
  rw [← hav, ← hbv, add_comm p v, add_comm q v,
    ← quadrantForward_add, ← quadrantForward_add, hpq]

/-- A nonzero pair representing the lattice congruence. -/
def PeriodPairs {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : Set (Quadrant d × Quadrant d) :=
  {t | t ≠ 0 ∧ cropDifference t.1 t.2 ∈ P}

theorem finite_minimal_periodPairs {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    {t | Minimal (· ∈ PeriodPairs P) t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a ha b hb hab hab'
  exact hab (le_antisymm hab' (hb.2 ha.1 hab'))

theorem crop_of_minimal_periodPairs {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (n : ℕ) (c : Quadrant d := periodDiagonal d n)
    (hmin : ∀ t, Minimal (· ∈ PeriodPairs (periodGroup x)) t →
      forward (t.1 + c) x = forward (t.2 + c) x) :
    ∀ a b : Quadrant d, cropDifference a b ∈ periodGroup x →
      forward (a + c) x = forward (b + c) x := by
  have hPWO : (PeriodPairs (periodGroup x)).IsPWO :=
    Set.isPWO_univ_iff.mpr (inferInstance : WellQuasiOrderedLE (Quadrant d × Quadrant d)) |>.mono
      (Set.subset_univ _)
  letI : WellFoundedLT (Quadrant d × Quadrant d) :=
    WellQuasiOrderedLE.to_wellFoundedLT
  have H (t : Quadrant d × Quadrant d) : cropDifference t.1 t.2 ∈ periodGroup x →
      forward (t.1 + c) x = forward (t.2 + c) x := by
    refine wellFounded_lt.induction (C := fun t : Quadrant d × Quadrant d =>
      cropDifference t.1 t.2 ∈ periodGroup x →
        forward (t.1 + c) x = forward (t.2 + c) x) t ?_
    intro t ih
    ·
      intro ht
      by_cases hzero : t = 0
      · rw [hzero]
        rfl
      obtain ⟨q, hqt, hq⟩ := hPWO.exists_le_minimal ⟨hzero, ht⟩
      let s : Quadrant d × Quadrant d := (t.1 - q.1, t.2 - q.2)
      have eq₁ : q.1 + s.1 = t.1 := quadrant_add_sub_of_le hqt.1
      have eq₂ : q.2 + s.2 = t.2 := quadrant_add_sub_of_le hqt.2
      have hqs : q + s = t := Prod.ext eq₁ eq₂
      have hslt : s < t := by
        apply lt_of_le_of_ne
        · exact ⟨fun i => Nat.sub_le _ _, fun i => Nat.sub_le _ _⟩
        · intro hs
          have hz : q + t = 0 + t := by rw [← hs, hqs, zero_add, hs]
          exact hq.1.1 (add_right_cancel hz)
      have hsum : cropDifference q.1 q.2 + cropDifference s.1 s.2 =
          cropDifference t.1 t.2 := by
        rw [← signedCrop_add, eq₁, eq₂]
      have hsP : cropDifference s.1 s.2 ∈ periodGroup x := by
        have hp := (periodGroup x).sub_mem ht hq.1.2
        rw [← hsum, add_comm, add_sub_cancel_right] at hp
        exact hp
      have hqeq := hmin q hq
      have hseq := ih s hslt hsP
      calc
        forward (t.1 + c) x = forward s.1 (forward (q.1 + c) x) := by
          rw [quadrantForward_add, ← eq₁]
          congr 1
          abel
        _ = forward q.2 (forward (s.1 + c) x) := by
          rw [hqeq, quadrantForward_add, quadrantForward_add]
          congr 1
          abel
        _ = forward (t.2 + c) x := by
          rw [hseq, quadrantForward_add, ← eq₂, add_assoc]
  exact fun a b => H (a, b)

def PeriodCropWorks {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (P : AddSubgroup (Fin d → ℤ)) (n : ℕ) : Prop :=
  ∀ a b : Quadrant d, cropDifference a b ∈ P →
    forward (a + periodDiagonal d n) x = forward (b + periodDiagonal d n) x

theorem exists_periodCropWorks {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    ∃ n, PeriodCropWorks x (periodGroup x) n := by
  classical
  let S := (finite_minimal_periodPairs (periodGroup x)).toFinset
  have hN (q : Quadrant d × Quadrant d) :
      Minimal (· ∈ PeriodPairs (periodGroup x)) q →
        ∃ n, ∀ m ≥ n, forward (q.1 + periodDiagonal d m) x =
          forward (q.2 + periodDiagonal d m) x :=
    fun h => period_crop_eventually h.1.2
  let N (q : Quadrant d × Quadrant d) := if h : Minimal (· ∈ PeriodPairs (periodGroup x)) q
    then (hN q h).choose else 0
  let n := S.sup N
  refine ⟨n, crop_of_minimal_periodPairs x n _ fun q hq => ?_⟩
  have hqS : q ∈ S := (Set.Finite.mem_toFinset _).mpr hq
  have hle : N q ≤ n := Finset.le_sup (f := N) hqS
  simp only [N, dif_pos hq] at hle
  exact (hN q hq).choose_spec _ hle

theorem measurableSet_periodCropWorks {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) (n : ℕ) :
    MeasurableSet {x : Quadrant d → A | PeriodCropWorks x P n} := by
  rw [show {x : Quadrant d → A | PeriodCropWorks x P n} =
      ⋂ a : Quadrant d, ⋂ b : Quadrant d, ⋂ (_ : cropDifference a b ∈ P),
        ⋂ u : Quadrant d, {x | x (u + (a + periodDiagonal d n)) =
          x (u + (b + periodDiagonal d n))} by
    ext x
    simp only [PeriodCropWorks, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h a b hab u => congrFun (h a b hab) u, fun h a b hab => funext (h a b hab)⟩]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)

theorem periodStratum_exists_periodCropWorks {d : ℕ} {A : Type u}
    (P : AddSubgroup (Fin d → ℤ)) (x : PeriodStratum d A P) :
    ∃ n, PeriodCropWorks x.val P n := by
  have hP := (periodGroup_eq_iff_stratum P x.val).mpr x.property
  obtain ⟨n, hn⟩ := exists_periodCropWorks x.val
  exact ⟨n, fun a b h => hn a b (hP.symm ▸ h)⟩

noncomputable def canonicalPeriodDepth {d : ℕ} {A : Type u} {P : AddSubgroup (Fin d → ℤ)}
    (x : PeriodStratum d A P) : ℕ :=
  letI : ∀ n, Decidable (PeriodCropWorks x.val P n) := Classical.decPred _
  Nat.find (periodStratum_exists_periodCropWorks P x)

theorem canonicalPeriodDepth_spec {d : ℕ} {A : Type u} {P : AddSubgroup (Fin d → ℤ)}
    (x : PeriodStratum d A P) :
    PeriodCropWorks x.val P (canonicalPeriodDepth x) := by
  classical
  exact Nat.find_spec (periodStratum_exists_periodCropWorks P x)

theorem measurable_canonicalPeriodDepth {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) :
    Measurable (canonicalPeriodDepth (P := P) (A := A)) := by
  classical
  exact measurable_find (periodStratum_exists_periodCropWorks P) fun n =>
    (measurableSet_periodCropWorks P n).preimage measurable_subtype_coe

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsCrop

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsLatticeBasis
section
                                      
                                  
                                                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

noncomputable def latticeAxisSign {r : ℕ} (i : Fin r) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun x j := if j = i then -x j else x j
  invFun y j := if j = i then -y j else y j
  left_inv x := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv y := by
    funext j
    by_cases h : j = i <;> simp [h]
  map_add' x y := by
    funext j
    by_cases h : j = i <;> simp [h, add_comm]

theorem latticeAxisSign_single {r : ℕ} (i : Fin r) :
    latticeAxisSign i (Pi.single i (1 : ℤ)) = -Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [latticeAxisSign, h, Pi.single_apply]

/-- A nonzero lattice vector is a positive multiple of one vector in an integral basis. -/
theorem exists_lattice_basis_axis {r : ℕ} (w : Fin r → ℤ) (hw : w ≠ 0) :
    ∃ (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (i : Fin r) (k : ℕ),
      0 < k ∧ w = k • e (Pi.single i 1) := by
  classical
  let N := Submodule.span ℤ ({w} : Set (Fin r → ℤ))
  have hrank : Module.finrank ℤ N = 1 := by
    let s := LinearMap.toSpanSingleton ℤ (Fin r → ℤ) w
    have hs : Function.Injective s := by
      intro a b hab
      have he : (a - b) • w = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hw)
    let e := LinearEquiv.ofInjective s hs
    have h := e.finrank_eq
    rw [Module.finrank_self] at h
    rw [← LinearMap.span_singleton_eq_range] at h
    exact h.symm
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin r))
  have hn : n = 1 := by
    have h := Module.finrank_eq_card_basis snf.bN
    simpa only [hrank, Fintype.card_fin, eq_comm] using h
  subst n
  let wn : N := ⟨w, Submodule.subset_span (Set.mem_singleton w)⟩
  let i : Fin r := snf.f 0
  let c : ℤ := snf.bN.repr wn 0 * snf.a 0
  have hrep : w = c • snf.bM i := by
    have v : snf.bN.repr wn 0 • snf.bN 0 = wn := by
      simpa using snf.bN.sum_repr wn
    have h := congrArg (fun x : N => x.val) v
    change snf.bN.repr wn 0 • (snf.bN 0 : Fin r → ℤ) = w at h
    rw [snf.snf, smul_smul] at h
    exact h.symm
  have hc : c ≠ 0 := fun h => hw (by simpa [h] using hrep)
  let e : (Fin r → ℤ) ≃+ (Fin r → ℤ) := snf.bM.equivFun.symm.toAddEquiv
  have he : e (Pi.single i 1) = snf.bM i := by
    change snf.bM.equivFun.symm (Pi.single i 1) = snf.bM i
    apply snf.bM.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [snf.bM.equivFun_self i]
    by_cases h : i = j <;> simp [Pi.single_apply, h, eq_comm]
  by_cases hpos : 0 < c
  · refine ⟨e, i, c.toNat, by omega, ?_⟩
    rw [he, ← natCast_zsmul, Int.toNat_of_nonneg hpos.le]
    exact hrep
  · have hneg : c < 0 := by omega
    refine ⟨(latticeAxisSign i).trans e, i, (-c).toNat, by omega, ?_⟩
    rw [AddEquiv.trans_apply, latticeAxisSign_single, map_neg, he, ← natCast_zsmul,
      Int.toNat_of_nonneg (by omega : 0 ≤ -c), smul_neg, neg_smul, neg_neg]
    exact hrep

noncomputable def latticeAxisSum {r : ℕ} (i : Fin r) (x : Fin r → ℤ) : ℤ :=
  ∑ j ∈ Finset.univ.erase i, x j

theorem latticeAxisSum_add {r : ℕ} (i : Fin r) (x y : Fin r → ℤ) :
    latticeAxisSum i (x + y) = latticeAxisSum i x + latticeAxisSum i y := by
  simp [latticeAxisSum, Finset.sum_add_distrib]

noncomputable def latticeShear {r : ℕ} (i : Fin r) (c : ℤ) (x : Fin r → ℤ) :
    Fin r → ℤ :=
  fun j => if j = i then x j + c * latticeAxisSum i x else x j

theorem latticeAxisSum_shear {r : ℕ} (i : Fin r) (c : ℤ) (x : Fin r → ℤ) :
    latticeAxisSum i (latticeShear i c x) = latticeAxisSum i x := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [latticeShear, (Finset.mem_erase.mp hj).1]

/-- Add a multiple of the other coordinates to one coordinate. -/
noncomputable def latticeShearEquiv {r : ℕ} (i : Fin r) (c : ℤ) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun := latticeShear i c
  invFun := latticeShear i (-c)
  left_inv x := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_shear]
      ring
    · simp [latticeShear, h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_shear]
      ring
    · simp [latticeShear, h]
  map_add' x y := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_add, Pi.add_apply]
      ring
    · simp [latticeShear, h]

theorem latticeShearEquiv_single_same {r : ℕ} (i : Fin r) (c : ℤ) :
    latticeShearEquiv i c (Pi.single i 1) = Pi.single i 1 := by
  have hz : latticeAxisSum i (Pi.single i 1) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Pi.single_apply, (Finset.mem_erase.mp hj).1]
  funext j
  change latticeShear i c (Pi.single i 1) j = _
  simp [latticeShear, hz]

theorem latticeShearEquiv_single_other {r : ℕ} (i j : Fin r) (c : ℤ) (h : j ≠ i) :
    latticeShearEquiv i c (Pi.single j 1) = Pi.single j 1 + c • Pi.single i 1 := by
  have hz : latticeAxisSum i (Pi.single j 1) = 1 := by
    unfold latticeAxisSum
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · intro hn
      exact (hn (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)).elim
  funext k
  change latticeShear i c (Pi.single j 1) k = _
  by_cases hk : k = i
  · simp [latticeShear, hk, hz, Pi.single_apply, Ne.symm h, zsmul_eq_mul]
  · simp [latticeShear, hk, Pi.single_apply]

theorem integralSite_nsmul {d : ℕ} (n : ℕ) (a : Quadrant d) :
    integralSite (n • a) = n • integralSite a := by
  funext i
  change ((n • a i : ℕ) : ℤ) = n • (a i : ℤ)
  simp [nsmul_eq_mul]

theorem integralSite_positivePart_of_nonneg {d : ℕ} {z : Fin d → ℤ} (hz : ∀ i, 0 ≤ z i) :
    integralSite (periodPositivePart z) = z := by
  funext i
  exact Int.toNat_of_nonneg (hz i)

theorem integralSite_positivePart_sub_negativePart {d : ℕ} (z : Fin d → ℤ) :
    integralSite (periodPositivePart z) - integralSite (periodNegativePart z) = z :=
  (signedCrop_eq_sub _ _).symm.trans (signedCrop_positive_negative z)

theorem exists_positive_site_nonzero {D r : ℕ} (hr : 0 < r)
    (f : (Fin D → ℤ) →+ (Fin r → ℤ)) (hf : Function.Surjective f) :
    ∃ p : Quadrant D, (∀ i, 0 < p i) ∧ f (integralSite p) ≠ 0 := by
  let one := periodDiagonal D 1
  by_cases h : f (integralSite one) = 0
  · obtain ⟨z, hz⟩ := hf (Pi.single ⟨0, hr⟩ 1)
    have hn : f z ≠ 0 := by
      rw [hz]
      intro e
      have e0 := congrFun e (⟨0, hr⟩ : Fin r)
      simp at e0
    have e : f (integralSite (periodPositivePart z)) -
        f (integralSite (periodNegativePart z)) = f z := by
      rw [← map_sub, integralSite_positivePart_sub_negativePart]
    by_cases hp : f (integralSite (periodPositivePart z)) = 0
    · refine ⟨one + periodNegativePart z, fun i => ?_, ?_⟩
      · change 0 < 1 + _
        omega
      rw [integralSite_add, map_add, h, zero_add]
      intro hn'
      rw [hp, hn', sub_self] at e
      exact hn e.symm
    · refine ⟨one + periodPositivePart z, fun i => ?_, ?_⟩
      · change 0 < 1 + _
        omega
      rw [integralSite_add, map_add, h, zero_add]
      exact hp
  · exact ⟨one, fun _ => Nat.zero_lt_one, h⟩

/-- A lattice basis whose columns are positive images after a common dilation.
One column has a representative that is strictly positive at every physical coordinate. -/
theorem exists_positive_lattice_basis {D r : ℕ} (hr : 0 < r)
    (f : (Fin D → ℤ) →+ (Fin r → ℤ)) (hf : Function.Surjective f) :
    ∃ (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (i : Fin r) (k : ℕ) (p : Quadrant D),
      0 < k ∧ (∀ j, 0 < p j) ∧ f (integralSite p) = k • e (Pi.single i 1) ∧
      ∀ j : Fin r, ∃ q : Quadrant D, f (integralSite q) = k • e (Pi.single j 1) := by
  classical
  obtain ⟨p, hp, hpn⟩ := exists_positive_site_nonzero hr f hf
  obtain ⟨e, i, k, hk, haxis⟩ := exists_lattice_basis_axis _ hpn
  have preimage (j : Fin r) : ∃ z, f z = k • e (Pi.single j 1) := hf _
  choose z hz using preimage
  let C := Finset.univ.sup (fun q : Fin r × Fin D => (z q.1 q.2).natAbs)
  let E := (latticeShearEquiv i C).trans e
  refine ⟨E, i, k, p, hk, hp, ?_, ?_⟩
  · simpa only [E, AddEquiv.trans_apply, latticeShearEquiv_single_same] using haxis
  intro j
  by_cases hj : j = i
  · subst j
    exact ⟨p, by simpa only [E, AddEquiv.trans_apply, latticeShearEquiv_single_same] using haxis⟩
  let y := z j + C • integralSite p
  have hy : ∀ a : Fin D, 0 ≤ y a := by
    intro a
    have hC : (z j a).natAbs ≤ C :=
      Finset.le_sup (f := fun q : Fin r × Fin D => (z q.1 q.2).natAbs) (Finset.mem_univ (j, a))
    have hCa : (C : ℤ) ≤ (C • integralSite p) a := by
      change (C : ℤ) ≤ (C : ℤ) * (p a : ℤ)
      exact_mod_cast Nat.le_mul_of_pos_right C (hp a)
    change 0 ≤ z j a + (C • integralSite p) a
    omega
  refine ⟨periodPositivePart y, ?_⟩
  rw [integralSite_positivePart_of_nonneg hy]
  change f (z j + C • integralSite p) =
    k • e (latticeShearEquiv i C (Pi.single j 1))
  rw [map_add, map_nsmul, hz, haxis, latticeShearEquiv_single_other i j C hj,
    map_add, map_zsmul, nsmul_add, natCast_zsmul]
  congr 1
  exact smul_comm C k _

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsLatticeBasis

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsExpansion
section
                                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def integralSiteHom (d : ℕ) : Quadrant d →+ (Fin d → ℤ) where
  toFun := integralSite
  map_zero' := integralSite_zero
  map_add' := integralSite_add

def PeriodLatticeModel.site {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Quadrant D →+ (Fin r → ℤ) × L.Torsion :=
  L.map.comp (integralSiteHom D)

def PeriodLatticeModel.proj {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Quadrant D →+ (Fin r → ℤ) :=
  (AddMonoidHom.fst _ _).comp L.site

theorem periodSite_eq_iff {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (a b : Quadrant D) :
    L.site a = L.site b ↔ cropDifference a b ∈ P := by
  rw [← sub_eq_zero, signedCrop_eq_sub, ← L.mem_ker, map_sub]
  rfl

theorem periodSite_difference_surj {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (v : (Fin r → ℤ) × L.Torsion) :
    ∃ a b : Quadrant D, L.site a - L.site b = v := by
  obtain ⟨x, hx⟩ := L.surjective v
  refine ⟨periodPositivePart x, periodNegativePart x, ?_⟩
  change L.map (integralSite (periodPositivePart x)) -
    L.map (integralSite (periodNegativePart x)) = v
  rw [← map_sub, integralSite_positivePart_sub_negativePart, hx]

def periodBasisMap {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) : Quadrant r →+ (Fin r → ℤ) :=
  e.toAddMonoidHom.comp (integralSiteHom r)

theorem periodBasisMap_injective {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) :
    Function.Injective (periodBasisMap e) :=
  e.injective.comp (integralSite_injective r)

theorem integralSite_single {r : ℕ} (i : Fin r) :
    integralSite (Pi.single i (1 : ℕ)) = Pi.single i (1 : ℤ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [integralSite]
  · simp [integralSite, hj]

theorem periodBasisMap_sum {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (q : Quadrant r) :
    periodBasisMap e q = ∑ j, q j • e (Pi.single j 1) := by
  classical
  have he : q = ∑ j : Fin r, q j • Pi.single j (1 : ℕ) := by
    conv_lhs => rw [← Finset.univ_sum_single q]
    congr 1
    funext j v
    by_cases hv : v = j
    · subst v
      simp
    · simp [hv]
  calc
    periodBasisMap e q = periodBasisMap e (∑ j : Fin r, q j • Pi.single j (1 : ℕ)) := congrArg _ he
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_nsmul]
      change q j • e (integralSite (Pi.single j 1)) = _
      rw [integralSite_single]

/-- Enlarge the image monoid by the nonnegative basis vectors. -/
def periodExpansionMonoid {D r : ℕ} (f : Quadrant D →+ (Fin r → ℤ))
    (b : Quadrant r →+ (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {v | ∃ a q, v = f a + b q}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b', q, rfl⟩
    refine ⟨a + b', p + q, ?_⟩
    rw [map_add, map_add]
    abel

/-- Finite residues provide one conductor for all enlarged sites and torsion values. -/
theorem periodExpansion_conductor {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (e : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (k : ℕ) (hk : 0 < k) (column : Fin r → Quadrant D)
    (hcol : ∀ j, L.proj (column j) = k • e (Pi.single j 1)) :
    ∃ c : Quadrant D,
      ∀ w ∈ periodExpansionMonoid L.proj (periodBasisMap e), ∀ f : L.Torsion,
        ∃ v : Quadrant D, L.site v = L.site c + (w, f) := by
  classical
  letI : Fintype L.Torsion := Fintype.ofFinite _
  let R := (Fin r → Fin k) × L.Torsion
  let vec (z : R) : (Fin r → ℤ) × L.Torsion :=
    (periodBasisMap e (fun j => (z.1 j).val), z.2)
  choose pos neg hdecomp using fun z : R => periodSite_difference_surj L (vec z)
  let c : Quadrant D := ∑ z : R, neg z
  have coversRem (z : R) : ∃ v : Quadrant D, L.site v = L.site c + vec z := by
    have cle : neg z ≤ c := by
      intro i
      change neg z i ≤ (∑ y : R, neg y) i
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (fun y (_ : y ∈ Finset.univ) => Nat.zero_le (neg y i))
        (Finset.mem_univ z)
    have hc : neg z + (c - neg z) = c := quadrant_add_sub_of_le cle
    refine ⟨(c - neg z) + pos z, ?_⟩
    rw [map_add, ← hdecomp]
    have ht : L.site (neg z) + L.site (c - neg z) = L.site c := by
      rw [← map_add, hc]
    rw [← ht]
    abel
  refine ⟨c, ?_⟩
  intro w hw f
  change ∃ a q : _, w = L.proj a + periodBasisMap e q at hw
  obtain ⟨a, q, rfl⟩ := hw
  let p : Quadrant D := ∑ j, (q j / k) • column j
  let whole : Quadrant r := fun j => k * (q j / k)
  let rem : Fin r → Fin k := fun j => ⟨q j % k, Nat.mod_lt _ hk⟩
  have hq : q = whole + fun j => (rem j).val := by
    funext j
    change q j = k * (q j / k) + q j % k
    exact (Nat.div_add_mod (q j) k).symm
  have hp : L.proj p = periodBasisMap e whole := by
    change L.proj (∑ j, (q j / k) • column j) = periodBasisMap e whole
    rw [map_sum, periodBasisMap_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul, hcol, smul_smul]
    change ((q j / k) * k) • e (Pi.single j 1) = (k * (q j / k)) • e (Pi.single j 1)
    rw [mul_comm]
  let z : R := (rem, f - (L.site (a + p)).2)
  have hsum : L.site (a + p) + vec z =
      (L.proj a + periodBasisMap e q, f) := by
    apply Prod.ext
    · change L.proj (a + p) + periodBasisMap e (fun j => (rem j).val) =
        L.proj a + periodBasisMap e q
      rw [map_add, hp, hq, map_add, add_assoc]
    · change (L.site (a + p)).2 + (f - (L.site (a + p)).2) = f
      abel
  obtain ⟨v, hv⟩ := coversRem z
  refine ⟨(a + p) + v, ?_⟩
  rw [map_add, hv, ← hsum]
  abel

/-- The enlarged monoid with its conductor and enough padding to align two given sites. -/
structure PeriodExpansion {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) where
  e : (Fin r → ℤ) ≃+ (Fin r → ℤ)
  conductor : Quadrant D
  cover : ∀ w ∈ periodExpansionMonoid L.proj (periodBasisMap e), ∀ f : L.Torsion,
    ∃ v : Quadrant D, L.site v = L.site conductor + (w, f)
  align : ∀ s t : Quadrant D, ∃ a b : Quadrant r,
    periodBasisMap e a - periodBasisMap e b = L.proj s - L.proj t ∧
    periodBasisMap e b - L.proj t ∈ periodExpansionMonoid L.proj (periodBasisMap e)

theorem exists_periodExpansion {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Nonempty (PeriodExpansion L) := by
  classical
  by_cases hr : 0 < r
  · let f : (Fin D → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨y, hy⟩ := L.surjective (z, 0)
      exact ⟨y, congrArg Prod.fst hy⟩
    obtain ⟨e, i, k, p, hk, hp, hpi, hcols⟩ := exists_positive_lattice_basis hr f hf
    choose column hcol using hcols
    obtain ⟨c, hc⟩ := periodExpansion_conductor L e k hk column hcol
    refine ⟨⟨e, c, hc, ?_⟩⟩
    intro s t
    let prep := e.symm (L.proj s - L.proj t)
    let a₀ := periodPositivePart prep
    let b₀ := periodNegativePart prep
    have h₀ : periodBasisMap e a₀ - periodBasisMap e b₀ = L.proj s - L.proj t := by
      change e (integralSite a₀) - e (integralSite b₀) = _
      rw [← map_sub, integralSite_positivePart_sub_negativePart]
      exact e.apply_symm_apply _
    obtain ⟨n, hn⟩ := exists_diagonal_bound t
    have ht : t ≤ n • p := fun j => by
      change t j ≤ n * p j
      exact (hn j).trans (Nat.le_mul_of_pos_right n (hp j))
    let q : Quadrant r := n • (k • Pi.single i 1)
    have hpad : periodBasisMap e q = L.proj (n • p) := by
      change periodBasisMap e (n • (k • Pi.single i 1)) = L.proj (n • p)
      simp only [map_nsmul]
      change n • k • e (integralSite (Pi.single i 1)) = n • f (integralSite p)
      rw [integralSite_single, hpi]
    refine ⟨a₀ + q, b₀ + q, ?_, ?_⟩
    · rw [map_add, map_add, add_sub_add_right_eq_sub, h₀]
    · refine ⟨n • p - t, b₀, ?_⟩
      rw [map_add, hpad]
      have hw : L.proj t + L.proj (n • p - t) = L.proj (n • p) := by
        rw [← map_add, quadrant_add_sub_of_le ht]
      rw [← hw]
      abel
  · replace hr : r = 0 := by omega
    subst r
    let e := AddEquiv.refl (Fin 0 → ℤ)
    obtain ⟨c, hc⟩ := periodExpansion_conductor L e 1 (by decide)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    refine ⟨⟨e, c, hc, fun _ _ => ⟨0, 0, Subsingleton.elim _ _, ?_⟩⟩⟩
    rw [show periodBasisMap e 0 - L.proj _ = 0 by exact Subsingleton.elim _ _]
    exact (periodExpansionMonoid L.proj (periodBasisMap e)).zero_mem

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsExpansion

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsNames
section
                                       
                                                               
                                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u v

open MeasureTheory

/-- Code a nonempty finite range by the least value of a Borel real embedding. -/
theorem exists_finiteRange_code (J : Type u) (Y : Type v) [Finite J] [Nonempty J]
    [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ c : (J → Y) → Cantor, Measurable c ∧
      (∀ a b, Set.range a = Set.range b → c a = c b) ∧
      ∀ a b, c a = c b → ∃ i j, a i = b j := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  let emb := embeddingReal Y
  have he := measurableEmbedding_embeddingReal Y
  let p (i : ℕ) (z : J → Y) : Prop := ∀ j : ℕ, emb (z (g i)) ≤ emb (z (g j))
  have hex (z : J → Y) : ∃ i, p i z := by
    obtain ⟨w, hw, hmin⟩ := Set.exists_min_image (Set.range z) emb (Set.finite_range _) (Set.range_nonempty _)
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨i, rfl⟩ := hg t
    exact ⟨i, fun j => hmin _ (Set.mem_range_self _)⟩
  let q (z : J → Y) := emb (z (g (Nat.find (hex z))))
  have hq : Measurable q := by
    refine Measurable.find (f := fun i z => emb (z (g i))) (p := p) ?_ ?_ hex
    · intro i
      exact he.measurable.comp (measurable_pi_apply _)
    · intro i
      change MeasurableSet {z : J → Y | ∀ j : ℕ, emb (z (g i)) ≤ emb (z (g j))}
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (he.measurable.comp (measurable_pi_apply (g i)))
        (he.measurable.comp (measurable_pi_apply (g j)))
  have hmin (z : J → Y) (w : Y) (hw : w ∈ Set.range z) : q z ≤ emb w := by
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨j, rfl⟩ := hg t
    exact Nat.find_spec (hex z) j
  obtain ⟨code, hm, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  refine ⟨code ∘ q, hm.comp hq, ?_, ?_⟩
  · intro a b hab
    apply congrArg code
    apply le_antisymm
    · exact hmin a _ (hab.symm ▸ Set.mem_range_self _)
    · exact hmin b _ (hab ▸ Set.mem_range_self _)
  · intro a b h
    exact ⟨g (Nat.find (hex a)), g (Nat.find (hex b)), he.injective (hinj h)⟩

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

abbrev Mono (E : PeriodExpansion L) := periodExpansionMonoid L.proj (periodBasisMap E.e)

abbrev Site (E : PeriodExpansion L) := E.Mono × L.Torsion

def val : E.Site →+ (Fin r → ℤ) × L.Torsion where
  toFun s := (s.1.val, s.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_injective : Function.Injective E.val := by
  intro a b h
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact congrArg (fun v : (Fin r → ℤ) × L.Torsion => v.1) h
  · exact congrArg (fun v : (Fin r → ℤ) × L.Torsion => v.2) h

def fromQuadrant (a : Quadrant D) : E.Site :=
  (⟨L.proj a, ⟨a, 0, by simp⟩⟩, (L.site a).2)

@[simp] theorem val_fromQuadrant (a : Quadrant D) : E.val (E.fromQuadrant a) = L.site a := rfl

def atBasis (q : Quadrant r) (f : L.Torsion) : E.Site :=
  (⟨periodBasisMap E.e q, ⟨0, q, by simp⟩⟩, f)

@[simp] theorem val_atBasis (q : Quadrant r) (f : L.Torsion) :
    E.val (E.atBasis q f) = (periodBasisMap E.e q, f) := rfl

theorem atBasis_add (a b : Quadrant r) (s t : L.Torsion) :
    E.atBasis (a + b) (s + t) = E.atBasis a s + E.atBasis b t := by
  apply E.val_injective
  rw [map_add, val_atBasis, val_atBasis, val_atBasis, map_add]
  rfl

noncomputable def rep (s : E.Site) : Quadrant D :=
  (E.cover s.1.val s.1.property s.2).choose

theorem rep_spec (s : E.Site) : L.site (E.rep s) = L.site E.conductor + E.val s :=
  (E.cover s.1.val s.1.property s.2).choose_spec

noncomputable def label {A : Type u} (x : PeriodStratum D A P) (s : E.Site) : A :=
  x.val (E.rep s + periodDiagonal D (canonicalPeriodDepth x))

theorem label_spec {A : Type u} (x : PeriodStratum D A P) (s : E.Site) (a : Quadrant D)
    (h : L.site a = L.site E.conductor + E.val s) :
    E.label x s = x.val (a + periodDiagonal D (canonicalPeriodDepth x)) := by
  have hr : L.site (E.rep s) = L.site a := (E.rep_spec s).trans h.symm
  simpa only [label, forward, zero_add] using
    congrFun (canonicalPeriodDepth_spec x (E.rep s) a ((periodSite_eq_iff L _ _).mp hr)) 0

theorem measurable_label {A : Type u} [MeasurableSpace A] [MeasurableEq A] (s : E.Site) :
    Measurable (fun x : PeriodStratum D A P => E.label x s) := by
  classical
  exact Measurable.find (p := fun n (x : PeriodStratum D A P) => PeriodCropWorks x.val P n)
    (f := fun n (x : PeriodStratum D A P) => x.val (E.rep s + periodDiagonal D n))
    (fun n => (measurable_pi_apply (E.rep s + periodDiagonal D n)).comp measurable_subtype_coe)
    (fun n => (measurableSet_periodCropWorks (A := A) P n).preimage measurable_subtype_coe)
    (periodStratum_exists_periodCropWorks P)

def EqualTails {A : Type u} (x y : PeriodStratum D A P) (s t : E.Site) : Prop :=
  ∀ w : E.Site, E.label x (s + w) = E.label y (t + w)

theorem EqualTails.pad {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) (q : E.Site) : E.EqualTails x y (s + q) (t + q) := by
  intro v
  simpa only [add_assoc] using h (q + v)

theorem equalTails_of_same_crop {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant D}
    (h : forward (a + periodDiagonal D (canonicalPeriodDepth x)) x.val =
      forward (b + periodDiagonal D (canonicalPeriodDepth y)) y.val) :
    E.EqualTails x y (E.fromQuadrant a) (E.fromQuadrant b) := by
  intro w
  have ha : L.site (a + E.rep w) = L.site E.conductor + E.val (E.fromQuadrant a + w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec]
    abel
  have hb : L.site (b + E.rep w) = L.site E.conductor + E.val (E.fromQuadrant b + w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec]
    abel
  rw [E.label_spec x _ _ ha, E.label_spec y _ _ hb]
  have he := congrFun h (E.rep w)
  simpa only [forward, add_assoc, add_left_comm] using he

theorem same_crop_of_equalTails {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) :
    forward (E.rep s + periodDiagonal D (canonicalPeriodDepth x)) x.val =
      forward (E.rep t + periodDiagonal D (canonicalPeriodDepth y)) y.val := by
  funext w
  have ha : L.site (E.rep s + w) = L.site E.conductor + E.val (s + E.fromQuadrant w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec, add_assoc]
  have hb : L.site (E.rep t + w) = L.site E.conductor + E.val (t + E.fromQuadrant w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec, add_assoc]
  have he := h (E.fromQuadrant w)
  rw [E.label_spec x _ _ ha, E.label_spec y _ _ hb] at he
  simpa only [forward, add_assoc, add_left_comm] using he

theorem self_of_equalTails {A : Type u} (x : PeriodStratum D A P) {s t : E.Site}
    (h : E.EqualTails x x s t) : s = t := by
  have he := E.same_crop_of_equalTails h
  have hp : cropDifference (E.rep s + periodDiagonal D (canonicalPeriodDepth x))
      (E.rep t + periodDiagonal D (canonicalPeriodDepth x)) ∈ P :=
    (x.property _).mpr ⟨_, _, he, rfl⟩
  rw [signedCrop_add, signedCrop_same, add_zero] at hp
  have hst := (periodSite_eq_iff L _ _).mpr hp
  rw [E.rep_spec, E.rep_spec] at hst
  exact E.val_injective (add_left_cancel hst)

theorem commonFuture_of_equalTails {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) : CommonFuture x.val y.val :=
  ⟨_, _, E.same_crop_of_equalTails h⟩

theorem equalTails_of_commonFuture {A : Type u} {x y : PeriodStratum D A P}
    (h : CommonFuture x.val y.val) :
    ∃ a b : Quadrant D, E.EqualTails x y (E.fromQuadrant a) (E.fromQuadrant b) := by
  have hc := quadrantFuture_trans (quadrantFuture_symm
    (quadrantFuture_shift x.val (periodDiagonal D (canonicalPeriodDepth x))))
    (quadrantFuture_trans h (quadrantFuture_shift y.val (periodDiagonal D (canonicalPeriodDepth y))))
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨a, b, E.equalTails_of_same_crop (by simpa only [quadrantForward_add] using hab)⟩

end PeriodExpansion

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsNames

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsPadding
section
                                   
                                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function

universe u v w

/-- Keep the initial coordinates of a site. -/
def periodHead {r s : ℕ} (hrs : r ≤ s) (q : Quadrant s) : Quadrant r :=
  fun i => q (i.castLE hrs)

/-- Zero the initial coordinates, retaining the rest. -/
def periodTail {s : ℕ} (r : ℕ) (q : Quadrant s) : Quadrant s :=
  fun i => if r ≤ i.val then q i else 0

/-- Embed a site in the initial coordinates, filling the rest with zeros. -/
def periodExtend {r s : ℕ} (q : Quadrant r) : Quadrant s :=
  fun i => if h : i.val < r then q ⟨i.val, h⟩ else 0

@[simp] theorem periodHead_add {r s : ℕ} (hrs : r ≤ s) (a b : Quadrant s) :
    periodHead hrs (a + b) = periodHead hrs a + periodHead hrs b := rfl

@[simp] theorem periodTail_add {s : ℕ} (r : ℕ) (a b : Quadrant s) :
    periodTail r (a + b) = periodTail r a + periodTail r b := by
  funext i
  simp only [periodTail, Pi.add_apply]
  split <;> simp_all

@[simp] theorem periodHead_zero {r s : ℕ} (hrs : r ≤ s) :
    periodHead hrs (0 : Quadrant s) = 0 := rfl

@[simp] theorem periodTail_zero {s : ℕ} (r : ℕ) :
    periodTail r (0 : Quadrant s) = 0 := by
  funext i
  simp [periodTail]

@[simp] theorem periodHead_extend {r s : ℕ} (hrs : r ≤ s) (q : Quadrant r) :
    periodHead hrs (periodExtend (s := s) q) = q := by
  funext i
  simp [periodHead, periodExtend, i.isLt]

@[simp] theorem periodTail_extend {r s : ℕ} (q : Quadrant r) :
    periodTail r (periodExtend (s := s) q) = 0 := by
  funext i
  by_cases hi : r ≤ i.val
  · simp [periodTail, periodExtend, hi, not_lt.mpr hi]
  · simp [periodTail, hi]

theorem periodHead_tail_injective {r s : ℕ} (hrs : r ≤ s) {a b : Quadrant s}
    (h₁ : periodHead hrs a = periodHead hrs b) (h₂ : periodTail r a = periodTail r b) :
    a = b := by
  funext i
  by_cases hi : i.val < r
  · exact congrFun h₁ ⟨i.val, hi⟩
  · simpa [periodTail, Nat.le_of_not_gt hi] using congrFun h₂ i

section Padding

variable {r s : ℕ} {A : Type u} {C : Type v} {K : Type w}
variable {code : K × A × Quadrant s → C}

/-- Add a constant stratum tag and record the coordinates in the new axes. -/
def periodPad (hrs : r ≤ s) (code : K × A × Quadrant s → C) (k : K)
    (x : Quadrant r → A) (q : Quadrant s) : C :=
  code (k, x (periodHead hrs q), periodTail r q)

theorem periodPad_crop {hrs : r ≤ s} (hcode : Injective code)
    {k l : K} {x y : Quadrant r → A} {a b : Quadrant s}
    (h : forward a (periodPad hrs code k x) = forward b (periodPad hrs code l y)) :
    k = l ∧ periodTail r a = periodTail r b ∧
    forward (periodHead hrs a) x = forward (periodHead hrs b) y := by
  have h0 := hcode (congrFun h 0)
  refine ⟨congrArg Prod.fst h0, ?_, ?_⟩
  · have htail : periodTail r (0 + a) = periodTail r (0 + b) :=
      congrArg (fun t : K × A × Quadrant s => t.2.2) h0
    simpa only [zero_add] using htail
  · funext v
    have hlabel : x (periodHead hrs (periodExtend v + a)) =
        y (periodHead hrs (periodExtend v + b)) :=
      congrArg (fun t : K × A × Quadrant s => t.2.1) (hcode (congrFun h (periodExtend v)))
    simpa only [periodHead_add, periodHead_extend, forward] using hlabel

theorem periodPad_free {hrs : r ≤ s} (hcode : Injective code) (k : K)
    {x : Quadrant r → A} (hx : HasFreeTranslates x) :
    HasFreeTranslates (periodPad hrs code k x) := by
  intro a b h
  obtain ⟨_, htail, hhead⟩ := periodPad_crop hcode h
  exact periodHead_tail_injective hrs (hx hhead) htail

theorem commonFuture_periodPad_same {hrs : r ≤ s} (hcode : Injective code) (k : K)
    (x y : Quadrant r → A) :
    CommonFuture x y ↔ CommonFuture (periodPad hrs code k x) (periodPad hrs code k y) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨periodExtend a, periodExtend b, ?_⟩
    funext v
    have hlabel := congrFun h (periodHead hrs v)
    simpa only [forward, periodPad, periodHead_add, periodHead_extend, periodTail_add,
      periodTail_extend, add_zero] using
        congrArg (fun c => code (k, c, periodTail r v)) hlabel
  · rintro ⟨a, b, h⟩
    exact ⟨periodHead hrs a, periodHead hrs b, (periodPad_crop hcode h).2.2⟩

theorem periodPad_tags_of_commonFuture {r' : ℕ} {hrs : r ≤ s} {hr's : r' ≤ s}
    (hcode : Injective code) {k l : K} {x : Quadrant r → A} {y : Quadrant r' → A}
    (h : CommonFuture (periodPad hrs code k x) (periodPad hr's code l y)) : k = l := by
  obtain ⟨a, b, hab⟩ := h
  exact congrArg Prod.fst (hcode (congrFun hab 0))

theorem measurable_periodPad [MeasurableSpace K] [MeasurableSpace A] [MeasurableSpace C]
    {hrs : r ≤ s} (hcode : Measurable code) (k : K) :
    Measurable (periodPad hrs code k) := by
  apply measurable_pi_lambda
  intro q
  exact hcode.comp (measurable_const.prodMk
    ((measurable_pi_apply (periodHead hrs q)).prodMk measurable_const))

end Padding

theorem periodQuotientRank_le (d : ℕ) (P : AddSubgroup (Fin d → ℤ)) :
    periodQuotientRank d P ≤ d := by
  let W := Submodule.span ℚ ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  have h := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at h
  change Module.finrank ℚ ((Fin d → ℚ) ⧸ W) ≤ d
  omega

theorem periodQuotientRank_lt_of_ne_bot (d : ℕ) (P : AddSubgroup (Fin d → ℤ))
    (hP : P ≠ ⊥) : periodQuotientRank d P < d := by
  classical
  let W := Submodule.span ℚ ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  have hw : W ≠ ⊥ := by
    intro hw
    apply hP
    apply le_antisymm _ bot_le
    intro h hh
    have hcast : (fun i : Fin d => (h i : ℚ)) ∈ W :=
      Submodule.subset_span ⟨h, hh, rfl⟩
    have hzero : (fun i : Fin d => (h i : ℚ)) = 0 := by
      simpa [hw] using hcast
    change h = 0
    funext i
    have hi : (h i : ℚ) = 0 := congrFun hzero i
    exact_mod_cast hi
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  have hp : 0 < Module.finrank ℚ W := Module.finrank_pos
  have he := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at he
  change Module.finrank ℚ ((Fin d → ℚ) ⧸ W) < d
  omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsPadding

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsGluing
section
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u v

/-- The two reductions on any one fixed eventual-period stratum. -/
def PeriodRankReduces (D : ℕ) (A : Type u) [MeasurableSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : Prop :=
  let r := periodQuotientRank D P
  (r = 0 → Smooth (PeriodStratumRel D A P)) ∧
    (0 < r → BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor))

/-- Interpret a smooth classification as a free, zero-dimensional array. -/
theorem smooth_borelReducible_zero {X : Type u} [MeasurableSpace X]
    {E : X → X → Prop} (hE : Smooth E) :
    BorelReducible E (FreeShiftRel 0 Cantor) := by
  obtain ⟨f, hf, hrel⟩ := hE
  let g (x : X) : FreeArray 0 Cantor :=
    ⟨fun _ => f x, fun {_ _} _ => Subsingleton.elim _ _⟩
  refine ⟨g, (measurable_pi_lambda _ fun _ => hf).subtype_mk, ?_⟩
  intro x y
  rw [hrel]
  constructor
  · intro h
    exact ⟨0, 0, by funext q; exact h⟩
  · rintro ⟨a, b, h⟩
    exact congrFun h 0

/-- Glue Borel rank-stratum reductions using constant tags and the added site coordinates. -/
theorem glue_periodRanks {D s : ℕ} {X : Type u} {A : Type v}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableEq A]
    (F : X → Quadrant D → A) (hF : Measurable F)
    (rankBound : ∀ x, periodQuotientRank D (periodGroup (F x)) ≤ s)
    (stratum : ∀ P, PeriodRankReduces D A P) :
    BorelReducible (fun x y => CommonFuture (F x) (F y)) (FreeShiftRel s Cantor) := by
  classical
  let Parent := AddSubgroup (Fin D → ℤ)
  letI : Countable Parent := countable_periodSubgroups D
  let Index := {P : Parent // periodQuotientRank D P ≤ s}
  let idx (x : X) : Index := ⟨periodGroup (F x), rankBound x⟩
  let fiber (p : Index) : Set X := {x | idx x = p}
  have hfiber (p : Index) : MeasurableSet (fiber p) := by
    change MeasurableSet {x | idx x = p}
    rw [show {x | idx x = p} = F ⁻¹' {z | periodGroup z = p.val} by
      ext x
      change idx x = p ↔ periodGroup (F x) = p.val
      refine ⟨congrArg Subtype.val, fun h => ?_⟩
      apply Subtype.ext
      exact h]
    exact (measurableSet_periodGroup_eq p.val).preimage hF
  obtain ⟨tag, htag⟩ := exists_injective_nat Index
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (ℕ × Cantor × Quadrant s)
  have branchExists (p : Index) :
      BorelReducible (fun x y : fiber p => CommonFuture (F x) (F y))
        (FreeShiftRel (periodQuotientRank D p.val) Cantor) := by
    have hP := stratum p.val
    have hP' : BorelReducible (PeriodStratumRel D A p.val)
        (FreeShiftRel (periodQuotientRank D p.val) Cantor) := by
      by_cases hp : periodQuotientRank D p.val = 0
      · have h := hP.1 hp
        rw [hp]
        exact smooth_borelReducible_zero h
      · exact hP.2 (Nat.pos_of_ne_zero hp)
    obtain ⟨g, hg, hrel⟩ := hP'
    let emb (x : fiber p) : PeriodStratum D A p.val :=
      ⟨F x, (periodGroup_eq_iff_stratum _ _).mp (congrArg Subtype.val x.property)⟩
    exact ⟨g ∘ emb, hg.comp (hF.comp measurable_subtype_coe).subtype_mk,
      fun x y => hrel (emb x) (emb y)⟩
  choose g hg hrel using branchExists
  let branch (p : Index) (x : fiber p) : FreeArray s Cantor :=
    ⟨periodPad p.property code (tag p) (g p x).val,
      periodPad_free hinj (tag p) (g p x).property⟩
  have hbranch (p : Index) : Measurable (branch p) :=
    ((measurable_periodPad hcode (tag p)).comp (measurable_subtype_coe.comp (hg p))).subtype_mk
  let f (x : X) : FreeArray s Cantor := branch (idx x) ⟨x, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    rw [show f ⁻¹' t = ⋃ p : Index, Subtype.val '' ((branch p) ⁻¹' t) by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        exact ⟨idx x, ⟨x, rfl⟩, hx, rfl⟩
      · rintro ⟨p, z, hz, rfl⟩
        obtain ⟨z, hzP⟩ := z
        subst p
        exact hz]
    exact MeasurableSet.iUnion fun p =>
      (MeasurableEmbedding.subtype_coe (hfiber p)).measurableSet_image.mpr ((hbranch p) ht)
  · have same {p q : Index} (x : fiber p) (y : fiber q) (h : p = q) :
        CommonFuture (F x) (F y) ↔ FreeShiftRel s Cantor (branch p x) (branch q y) := by
      subst q
      exact (hrel p x y).trans (commonFuture_periodPad_same hinj (tag p) _ _)
    intro x y
    constructor
    · intro h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (Subtype.ext (periodGroup_eq_of_commonFuture h))).mp h
    · intro h
      have htag' : tag (idx x) = tag (idx y) := periodPad_tags_of_commonFuture hinj h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (htag htag')).mpr h

theorem freeReplacement_of_periodRanks (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (cantorRank : ∀ D P, PeriodRankReduces D Cantor P)
    (arbitraryRank : ∀ D P, PeriodRankReduces D A P) :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) := by
  constructor
  · intro d _
    exact glue_periodRanks id measurable_id
      (fun x => periodQuotientRank_le d (periodGroup x)) (cantorRank d)
  · intro D hD
    have h := glue_periodRanks (X := NonfreeArray D A) (s := D - 1)
      Subtype.val measurable_subtype_coe (fun x => by
        have hp : periodGroup x.val ≠ ⊥ := fun e => x.property ((periodGroup_eq_bot_iff x.val).mp e)
        have hr := periodQuotientRank_lt_of_ne_bot D (periodGroup x.val) hp
        omega) (arbitraryRank D)
    obtain ⟨f, hf, hr⟩ := h
    exact ⟨Subtype.val ∘ f, measurable_subtype_coe.comp hf, hr⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsGluing

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsRank
section
                                   
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

noncomputable def orbitNames {A : Type u} (x : PeriodStratum D A P) (q : Quadrant r)
    (g : L.Torsion) (v : E.Site) : A :=
  E.label x (E.atBasis q g + v)

theorem orbitNames_range_of_equalTails {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant r} {s t : L.Torsion}
    (h : E.EqualTails x y (E.atBasis a s) (E.atBasis b t)) :
    Set.range (E.orbitNames x a) = Set.range (E.orbitNames y b) := by
  have incl {x' y' : PeriodStratum D A P} {a' b' : Quadrant r} {s' t' : L.Torsion}
      (h' : E.EqualTails x' y' (E.atBasis a' s') (E.atBasis b' t')) :
      Set.range (E.orbitNames x' a') ⊆ Set.range (E.orbitNames y' b') := by
    rintro _ ⟨z, rfl⟩
    refine ⟨t' + (z - s'), ?_⟩
    funext u
    have eq := (EqualTails.pad E h' (E.atBasis 0 (z - s'))) u
    rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_zero] at eq
    rw [show s' + (z - s') = z by abel] at eq
    exact eq.symm
  exact le_antisymm (incl h) (incl (fun u => (h u).symm))

/-- Alignment in the free lattice, with the remaining finite torsion lag. -/
theorem equalTails_at_basis_of_commonFuture {A : Type u} {x y : PeriodStratum D A P}
    (h : CommonFuture x.val y.val) :
    ∃ (a b : Quadrant r) (f : L.Torsion),
      E.EqualTails x y (E.atBasis a 0) (E.atBasis b f) := by
  obtain ⟨s, t, ht⟩ := E.equalTails_of_commonFuture h
  obtain ⟨a, b, hdiff, hpad⟩ := E.align s t
  let w : E.Site := (⟨periodBasisMap E.e b - L.proj t, hpad⟩, -(L.site s).2)
  have hw₁ : E.fromQuadrant s + w = E.atBasis a 0 := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj s + (periodBasisMap E.e b - L.proj t) = periodBasisMap E.e a
      calc
        L.proj s + (periodBasisMap E.e b - L.proj t) =
            (L.proj s - L.proj t) + periodBasisMap E.e b := by abel
        _ = periodBasisMap E.e a := by rw [← hdiff]; abel
    · change (L.site s).2 + -(L.site s).2 = 0
      exact add_neg_cancel _
  have hw₂ : E.fromQuadrant t + w = E.atBasis b ((L.site t).2 - (L.site s).2) := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj t + (periodBasisMap E.e b - L.proj t) = periodBasisMap E.e b
      abel
    · change (L.site t).2 + -(L.site s).2 = (L.site t).2 - (L.site s).2
      rw [sub_eq_add_neg]
  have hh := EqualTails.pad E ht w
  rw [hw₁, hw₂] at hh
  exact ⟨a, b, _, hh⟩

end PeriodExpansion

/-- Names of expanded configurations in the free quotient coordinates. -/
theorem periodStratum_reduces_to_free {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor) := by
  obtain ⟨E⟩ := exists_periodExpansion L
  let X := PeriodStratum D A P
  let Z := E.Site → A
  obtain ⟨code, hcode, hcodeConst, hcodeReflect⟩ := exists_finiteRange_code L.Torsion Z
  let name (x : X) (q : Quadrant r) := code (E.orbitNames x q)
  have hmeas : Measurable name := by
    apply measurable_pi_lambda
    intro q
    apply hcode.comp
    apply measurable_pi_lambda
    intro g
    apply measurable_pi_lambda
    intro u
    exact E.measurable_label (E.atBasis q g + u)
  have decode {x y : X} {a b : Quadrant r}
      (h : name x a = name y b) :
      ∃ s t, E.EqualTails x y (E.atBasis a s) (E.atBasis b t) := by
    obtain ⟨s, t, ht⟩ := hcodeReflect _ _ h
    exact ⟨s, t, fun u => congrFun ht u⟩
  have hfree (x : X) : HasFreeTranslates (name x) := by
    intro a b hab
    obtain ⟨s, t, ht⟩ := decode (by simpa only [forward, zero_add] using congrFun hab 0)
    have hs := E.self_of_equalTails x ht
    apply periodBasisMap_injective E.e
    exact congrArg (fun u : E.Site => u.1.val) hs
  refine ⟨fun x => ⟨name x, hfree x⟩, hmeas.subtype_mk, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨a, b, g, htail⟩ := E.equalTails_at_basis_of_commonFuture h
    refine ⟨a, b, ?_⟩
    funext v
    change name x (v + a) = name y (v + b)
    apply hcodeConst
    apply E.orbitNames_range_of_equalTails
    have hv := PeriodExpansion.EqualTails.pad E htail (E.atBasis v 0)
    rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_comm a v, add_comm b v] at hv
    exact hv
  · rintro ⟨a, b, hab⟩
    obtain ⟨s, t, ht⟩ := decode (by simpa only [forward, zero_add] using congrFun hab 0)
    exact E.commonFuture_of_equalTails ht

/-- A fixed period stratum is smooth at rank zero and otherwise reduces to a free Cantor shift. -/
theorem periodRankReduction_proof
    (D : ℕ) (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : PeriodRankReduces D A P := by
  obtain ⟨L⟩ := exists_periodLatticeModel D P
  have hr := periodStratum_reduces_to_free L A
  constructor
  · intro hzero
    rw [hzero] at hr
    obtain ⟨f, hf, hrel⟩ := hr
    refine ⟨fun x => (f x).val 0, (measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp hf), ?_⟩
    intro x y
    rw [hrel]
    constructor
    · rintro ⟨a, b, h⟩
      have hh := congrFun h 0
      change (f x).val (0 + a) = (f y).val (0 + b) at hh
      rwa [Subsingleton.elim (0 + a) 0, Subsingleton.elim (0 + b) 0] at hh
    · intro h
      refine ⟨0, 0, ?_⟩
      funext w
      change (f x).val (w + 0) = (f y).val (w + 0)
      exact Subsingleton.elim (0 : Quadrant 0) (w + 0) ▸ h
  · intro _
    exact hr

/-- Padding and tagging combine all eventual-period strata into one free shift. -/
theorem freeReplacement_proof
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) :=
  freeReplacement_of_periodRanks A (fun D P => periodRankReduction_proof D Cantor P)
    (fun D P => periodRankReduction_proof D A P)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsRank

-- BEGIN COMPLETE MODULE Solutions.ComparisonPeriods
section
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem periodRankReduction (D : ℕ) (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : PeriodRankReduces D A P :=
  periodRankReduction_proof D A P

theorem freeReplacement (A : Type*) [MeasurableSpace A] [StandardBorelSpace A] :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) :=
  freeReplacement_proof A

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonPeriods

-- BEGIN COMPLETE MODULE Solutions.ComparisonPolygon
section
                                      
                                            
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def pairCode (a : Bool × Bool) (i : Fin 2) : Bool := if i = 0 then a.1 else a.2

theorem pairCode_injective : Function.Injective pairCode := by
  intro x y he
  exact Prod.ext (by simpa [pairCode] using congrFun he (0 : Fin 2))
    (by simpa [pairCode] using congrFun he (1 : Fin 2))

theorem residualPolygonEmbedding (r : ℕ) (hr : 1 ≤ r) :
    (∃ f : FreeArray r Cantor → StrongResidualArray (r + 2),
      Continuous f ∧ Function.Injective f ∧
        ∀ x y, FreeShiftRel r Cantor x y ↔ StrongResidualRel (r + 2) (f x) (f y)) ∧
    BorelReducible (ShiftRel r Cantor) (StrongResidualRel (r + 2)) := by
  let C := concretePolygonClock r
  letI : Countable (PolygonGroup C) := Function.Surjective.countable (f := C.projectLattice)
    (QuotientAddGroup.mk'_surjective C.embed.range)
  obtain ⟨read, mark, hread, hmark⟩ := exists_rayTables (PolygonGroup C)
  obtain ⟨code, continuousCode, injectiveCode⟩ := exists_continuous_cantorArrayCode (Quadrant r)
  let toTracks (x : Quadrant r → Cantor) := polygonCode C read mark code x
  let f (x : FreeArray r Cantor) : StrongResidualArray (r + 2) :=
    ⟨markerPack C.axis pairCode (toTracks x.val), markerPack_preserves_strongResidual C.axis
      pairCode_injective (polygonCode_strongResidual C read mark injectiveCode hread hmark x)⟩
  have tracksContinuous : Continuous toTracks := polygonCode_continuous C read mark continuousCode
  have isContinuous : Continuous f :=
    ((markerPack_continuous C.axis pairCode).comp
      (tracksContinuous.comp continuous_subtype_val)).subtype_mk _
  have isInjective : Function.Injective f := fun _ _ he => Subtype.ext
    (polygonCode_injective C read mark injectiveCode hread
      (markerPack_injective C.axis pairCode_injective (congrArg Subtype.val he)))
  have reduces (x y : FreeArray r Cantor) : FreeShiftRel r Cantor x y ↔
      StrongResidualRel (r + 2) (f x) (f y) :=
    (polygonCode_commonFuture C read mark injectiveCode hread hmark x.val y.val).trans
      (markerPack_commonFuture_iff C.axis pairCode_injective _ _).symm
  have meas : Measurable f :=
    ((markerPack_measurable C.axis pairCode).comp
      (tracksContinuous.measurable.comp measurable_subtype_coe)).subtype_mk
  exact ⟨⟨f, isContinuous, isInjective, reduces⟩,
    ((freeReplacement Bool).1 r hr).trans ⟨f, meas, reduces⟩⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonPolygon

-- BEGIN COMPLETE MODULE ComparisonProof.VerticalProduct
section
                                   
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem strongResidual_absorbs_sum {d : ℕ} (axis : Fin d) :
    BorelReducible (SumRel (StrongResidualRel d) (StrongResidualRel d)) (StrongResidualRel d) := by
  let track (b : Bool) (x : StrongResidualArray d) (u : Quadrant d) := (b, x.val u)
  have strong (b : Bool) (x : StrongResidualArray d) : HasStrongResidualDisagreements (track b x) := by
    intro L hL h hn
    obtain ⟨m, hm⟩ := x.property L hL h hn
    refine ⟨m, fun N => ?_⟩
    obtain ⟨u, hu, he, ne⟩ := hm N
    exact ⟨u, hu, he, fun eq => ne (congrArg Prod.snd eq)⟩
  let tag (b : Bool) (x : StrongResidualArray d) : StrongResidualArray d :=
    ⟨markerPack axis pairCode (track b x), markerPack_preserves_strongResidual axis pairCode_injective (strong b x)⟩
  have tm (b : Bool) : Measurable (tag b) :=
    ((markerPack_measurable axis pairCode).comp (measurable_pi_lambda _ fun u =>
      measurable_const.prodMk ((measurable_pi_apply u).comp measurable_subtype_coe))).subtype_mk
  refine ⟨Sum.elim (tag false) (tag true), (tm false).sumElim (tm true), ?_⟩
  have htag (b c : Bool) (x y : StrongResidualArray d) :
      StrongResidualRel d (tag b x) (tag c y) ↔ b = c ∧ StrongResidualRel d x y := by
    change CommonFuture (markerPack axis pairCode (track b x))
      (markerPack axis pairCode (track c y)) ↔ b = c ∧ CommonFuture x.val y.val
    rw [markerPack_commonFuture_iff axis pairCode_injective]
    constructor
    · rintro ⟨a, b', eq⟩
      exact ⟨congrArg Prod.fst (congrFun eq 0), a, b', funext (fun u => congrArg Prod.snd (congrFun eq u))⟩
    · rintro ⟨rfl, a, b', eq⟩
      exact ⟨a, b', funext fun u => Prod.ext rfl (congrFun eq u)⟩
  intro x y
  cases x <;> cases y <;> simp [SumRel, htag]

theorem strongBinary_to_successorStrong {d : ℕ} (hd : 2 ≤ d) :
    BorelReducible (StrongResidualRel d) (StrongResidualRel (d + 1)) := by
  obtain ⟨word, hw⟩ := exists_separatingWord
  let f (x : StrongResidualArray d) : StrongResidualArray (d + 1) :=
    ⟨markerPack (Fin.last d) pairCode (binaryVerticalTracks word x.val),
      markerPack_preserves_strongResidual (Fin.last d) pairCode_injective
        (binaryVerticalTracks_strong hd hw x.property)⟩
  have meas : Measurable f := ((markerPack_measurable (Fin.last d) pairCode).comp
    (measurable_pi_lambda _ fun u => ((measurable_pi_apply (frontSite u)).comp measurable_subtype_coe).prodMk
      measurable_const)).subtype_mk
  refine ⟨f, meas, ?_⟩
  intro x y
  change CommonFuture x.val y.val ↔ CommonFuture
    (markerPack (Fin.last d) pairCode (binaryVerticalTracks word x.val))
    (markerPack (Fin.last d) pairCode (binaryVerticalTracks word y.val))
  rw [markerPack_commonFuture_iff (Fin.last d) pairCode_injective]
  constructor
  · rintro ⟨a, b, eq⟩
    exact ⟨joinSite a 0, joinSite b 0, funext fun u => by
      simpa only [forward, binaryVerticalTracks, frontSite_add, frontSite_joinSite, lastSite_add,
        lastSite_joinSite, add_zero, Prod.mk.injEq, and_true] using congrFun eq (frontSite u)⟩
  · rintro ⟨a, b, eq⟩
    exact ⟨frontSite a, frontSite b, (binaryVerticalTracks_crops hw eq).2⟩

theorem strongBinaryProduct_to_successorStrong {d : ℕ} (hd : 2 ≤ d) :
    BorelReducible (ProdRel (StrongResidualRel d) E1) (StrongResidualRel (d + 1)) := by
  obtain ⟨label, labelMeas, occur⟩ := exists_cofinal_tailLabel
    (fun (u : Quadrant d) x => x u) (fun _ => continuous_apply _) (by
      intro x y he
      by_contra! e
      exact he (funext e))
  obtain ⟨word, hw⟩ := exists_separatingWord
  let X := StrongResidualArray d × (ℕ → Cantor)
  let lift (x : StrongResidualArray d) : InfiniteTailOrbitArray d Bool := ⟨x.val, strongBinary_hasInfiniteTail hd x⟩
  have liftMeas : Measurable lift := measurable_subtype_coe.subtype_mk
  let triple (p : X) (u : Quadrant (d + 1)) : ThreeBits :=
    (p.1.val (frontSite u), word (lastSite u), p.2 (lastSite u) (label (infiniteTailForward (frontSite u) (lift p.1))))
  have hmeas : Measurable triple := by
    apply measurable_pi_lambda
    intro u
    have value : Measurable fun p : X => p.1.val (frontSite u) :=
      (measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_fst)
    have idx : Measurable fun p : X => label (infiniteTailForward (frontSite u) (lift p.1)) :=
      labelMeas.comp ((infiniteTailForward_measurable (frontSite u)).comp (liftMeas.comp measurable_fst))
    exact value.prodMk (measurable_const.prodMk
      (measurable_countable_eval ((measurable_pi_apply _).comp measurable_snd) idx))
  have hstrong (p : X) : HasStrongResidualDisagreements (triple p) := by
    intro L hL h hn
    obtain ⟨m, hm⟩ := binaryVerticalTracks_strong hd hw p.1.property L hL h hn
    refine ⟨m, fun N => ?_⟩
    obtain ⟨u, hu, hl, hdis⟩ := hm N
    exact ⟨u, hu, hl, fun eq => hdis (congrArg (fun a : ThreeBits => (a.1, a.2.1)) eq)⟩
  let f (p : X) : StrongResidualArray (d + 1) := ⟨markerPack (Fin.last d) threeBitCode (triple p),
    markerPack_preserves_strongResidual (Fin.last d) threeBitCode_injective (hstrong p)⟩
  refine ⟨f, ((markerPack_measurable (Fin.last d) threeBitCode).comp hmeas).subtype_mk, ?_⟩
  intro x y
  change ProdRel (StrongResidualRel d) E1 x y ↔ CommonFuture
    (markerPack (Fin.last d) threeBitCode (triple x)) (markerPack (Fin.last d) threeBitCode (triple y))
  rw [markerPack_commonFuture_iff (Fin.last d) threeBitCode_injective]
  constructor
  · rintro ⟨⟨a, b, eq⟩, n, hn⟩
    refine ⟨joinSite a n, joinSite b n, funext fun u => ?_⟩
    have e : forward (frontSite u + a) x.1.val = forward (frontSite u + b) y.1.val := by
      simpa only [forward_add_eq] using congrArg (forward (frontSite u)) eq
    have labels : label (infiniteTailForward (frontSite u + a) (lift x.1)) =
        label (infiniteTailForward (frontSite u + b) (lift y.1)) := congrArg label (Subtype.ext e)
    have xy : x.1.val (frontSite u + a) = y.1.val (frontSite u + b) := congrFun eq (frontSite u)
    have ab := hn (lastSite u + n) (Nat.le_add_left n (lastSite u))
    simp only [forward, triple, frontSite_add, lastSite_add, frontSite_joinSite, lastSite_joinSite, xy, labels, ab]
  · rintro ⟨a, b, eq⟩
    have tracks : forward a (binaryVerticalTracks word x.1.val) =
        forward b (binaryVerticalTracks word y.1.val) :=
      funext fun u => congrArg (fun p : ThreeBits => (p.1, p.2.1)) (congrFun eq u)
    obtain ⟨vEq, hfront⟩ := binaryVerticalTracks_crops hw tracks
    refine ⟨⟨frontSite a, frontSite b, hfront⟩, lastSite a, ?_⟩
    intro t ht
    funext j
    obtain ⟨s, z, hs, hz, hj⟩ := occur (lift x.1) (frontSite a) j
    let u : Quadrant d := fun i => s i - frontSite a i
    have ha : u + frontSite a = s := funext fun i => Nat.sub_add_cancel (hs i)
    have crop : forward s x.1.val = forward (u + frontSite b) y.1.val := by
      rw [← ha, ← forward_add_eq, ← forward_add_eq, hfront]
    have hx : infiniteTailForward (u + frontSite a) (lift x.1) = z :=
      Subtype.ext (by rw [ha, hz]; rfl)
    have hy : infiniteTailForward (u + frontSite b) (lift y.1) = z := Subtype.ext (crop.symm.trans hz.symm)
    have te : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
    have te' : t - lastSite a + lastSite b = t := by rwa [← vEq]
    have bit := congrArg (fun p : ThreeBits => p.2.2) (congrFun eq (joinSite u (t - lastSite a)))
    simpa only [forward, triple, frontSite_add, lastSite_add, frontSite_joinSite, lastSite_joinSite,
      hx, hy, hj, te, te'] using bit

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.VerticalProduct

-- BEGIN COMPLETE MODULE ComparisonProof.PartitionGluing
section
                                
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem borelReducible_complement_split {X : Type*} [MeasurableSpace X] (E : X → X → Prop)
    (P : Set X) (hP : MeasurableSet P)
    (same : ∀ x y, E x y → (x ∈ P ↔ y ∈ P)) :
    BorelReducible E (SumRel (fun x y : P => E x.val y.val)
      (fun x y : (Pᶜ : Set X) => E x.val y.val)) := by
  classical
  let split (x : X) : P ⊕ (Pᶜ : Set X) :=
    if hx : x ∈ P then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  refine ⟨split, ?_, ?_⟩
  · intro S hS
    have e : split ⁻¹' S =
        Subtype.val '' ((Sum.inl : P → P ⊕ (Pᶜ : Set X)) ⁻¹' S) ∪
        Subtype.val '' ((Sum.inr : (Pᶜ : Set X) → P ⊕ (Pᶜ : Set X)) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
      constructor
      · intro hx
        by_cases hp : x ∈ P
        · exact Or.inl ⟨⟨x, hp⟩, by simpa [split, hp] using hx, rfl⟩
        · exact Or.inr ⟨⟨x, hp⟩, by simpa [split, hp] using hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · simpa [split, x.property] using hx
        · have hp : (x : X) ∉ P := x.property
          simpa [split, hp] using hx
    rw [e]
    exact ((MeasurableEmbedding.subtype_coe hP).measurableSet_image.mpr
      (hS.preimage measurable_inl)).union
      ((MeasurableEmbedding.subtype_coe hP.compl).measurableSet_image.mpr
        (hS.preimage measurable_inr))
  · intro x y
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [split, hx, hy, SumRel]
    · exact fun h => hy ((same x y h).mp hx)
    · exact fun h => hx ((same x y h).mpr hy)

private def binaryTag {d : ℕ} (b : Bool) (x : Quadrant d → Bool) (v : Quadrant d) : Bool × Bool :=
  (b, x v)

private theorem binaryTag_related_iff {d : ℕ} (a b : Bool) (x y : Quadrant d → Bool) :
    CommonFuture (binaryTag a x) (binaryTag b y) ↔ a = b ∧ CommonFuture x y := by
  constructor
  · rintro ⟨p, q, h⟩
    exact ⟨congrArg Prod.fst (congrFun h 0), p, q,
      funext fun v => congrArg Prod.snd (congrFun h v)⟩
  · rintro ⟨rfl, p, q, h⟩
    exact ⟨p, q, funext fun v => congrArg (fun b => (a, b)) (congrFun h v)⟩

theorem binaryShift_absorbs_sum {d : ℕ} (axis : Fin d) :
    BorelReducible (SumRel (ShiftRel d Bool) (ShiftRel d Bool)) (ShiftRel d Bool) := by
  let tag := Sum.elim (binaryTag (d := d) false) (binaryTag true)
  have htag (b : Bool) : Measurable (binaryTag (d := d) b) :=
    measurable_pi_lambda _ fun u => measurable_const.prodMk (measurable_pi_apply u)
  have h : BorelReducible (SumRel (ShiftRel d Bool) (ShiftRel d Bool)) (ShiftRel d (Bool × Bool)) := by
    refine ⟨tag, (htag false).sumElim (htag true), ?_⟩
    intro x y
    cases x <;> cases y <;>
      simp [tag, ShiftRel, SumRel, binaryTag_related_iff]
  exact h.trans (markerPack_reduces axis twoBitCode_injective)

theorem tagged_partition_reduces {X Y I : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    {E : X → X → Prop} {F : Y → Y → Prop} (i : X → I)
    (fits : ∀ j, MeasurableSet {x | i x = j}) (invariant : ∀ x y, E x y → i x = i y)
    (reductions : ∀ j, BorelReducible (fun x y : {x // i x = j} => E x.val y.val) F)
    (tag : I → Y → Y) (htag : ∀ j, Measurable (tag j))
    (isolates : ∀ j k x y, F (tag j x) (tag k y) ↔ j = k ∧ F x y) :
    BorelReducible E F := by
  classical
  choose g hg hred using reductions
  let branch (j : I) (x : {x // i x = j}) := tag j (g j x)
  let f (x : X) := branch (i x) ⟨x, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro S hS
    have eq : f ⁻¹' S = ⋃ j : I, Subtype.val '' ((branch j) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        exact ⟨i x, ⟨x, rfl⟩, hx, rfl⟩
      · rintro ⟨j, ⟨z, hz⟩, hm, rfl⟩
        subst j
        exact hm
    rw [eq]
    exact MeasurableSet.iUnion fun j => (MeasurableEmbedding.subtype_coe (fits j)).measurableSet_image.mpr
      (hS.preimage ((htag j).comp (hg j)))
  · intro x y
    have same {j k : I} (x' : {x // i x = j}) (y' : {x // i x = k}) (e : j = k) :
        E x'.val y'.val ↔ F (branch j x') (branch k y') := by
      subst k
      exact (hred j x' y').trans ((isolates j j _ _).trans (and_iff_right rfl)).symm
    constructor
    · intro h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (invariant x y h)).mp h
    · intro h
      have hj : i x = i y := ((isolates (i x) (i y) _ _).mp h).1
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ hj).mpr h


theorem countable_partition_to_cantorShift {d : ℕ} {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop} (index : X → ℕ) (hindex : Measurable index)
    (invariant : ∀ x y, E x y → index x = index y)
    (branch : ∀ j, BorelReducible (fun x y : {x // index x = j} => E x.val y.val)
      (ShiftRel d Cantor)) :
    BorelReducible E (ShiftRel d Cantor) := by
  obtain ⟨code, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  let addTag (n : ℕ) (x : Quadrant d → Cantor) : Quadrant d → Cantor :=
    fun u => code (n, x u)
  refine tagged_partition_reduces index
    (fun j => (MeasurableSet.singleton j).preimage hindex) invariant branch addTag
    (fun j => measurable_pi_lambda _ fun u => hc.comp (measurable_const.prodMk
      (measurable_pi_apply u))) ?_
  intro j k x y
  constructor
  · rintro ⟨a, b, eq⟩
    have pairs (u : Quadrant d) : (j, x (u + a)) = (k, y (u + b)) :=
      hinj (congrFun eq u)
    exact ⟨congrArg Prod.fst (pairs 0), a, b, funext fun u => congrArg Prod.snd (pairs u)⟩
  · rintro ⟨rfl, a, b, eq⟩
    exact ⟨a, b, funext fun u => congrArg (fun z => code (j, z)) (congrFun eq u)⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.PartitionGluing

-- BEGIN COMPLETE MODULE ComparisonProof.ResidualDefects
section
                                   
                                      
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem free_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (h : CommonFuture x y) : HasFreeTranslates x ↔ HasFreeTranslates y := by
  rw [← periodGroup_eq_bot_iff, ← periodGroup_eq_bot_iff, periodGroup_eq_of_commonFuture h]

theorem residual_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) :
    HasResidualDisagreements x ↔ HasResidualDisagreements y := by
  constructor
  · intro h L hL t ht hzero
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mp (h L hL t ht hzero)
  · intro h L hL t ht hzero
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mpr (h L hL t ht hzero)

theorem strongResidual_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) :
    HasStrongResidualDisagreements x ↔ HasStrongResidualDisagreements y := by
  constructor
  · intro h L hL t ht
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mp (h L hL t ht)
  · intro h L hL t ht
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mpr (h L hL t ht)

abbrev MarkTest (d : ℕ) := (Fin d → ℤ) → (Fin d → ℤ) → Prop

abbrev MarkDefectIndex (d : ℕ) := Option ((Fin d → ℤ) × (Fin d → ℤ))

/-- In the marked complement, a nonfree array has the distinguished defect.
A free array has a defect indexed by one affine-level test that it fails. -/
def markDefect {d : ℕ} (test : MarkTest d) (x : Quadrant d → Bool) :
    MarkDefectIndex d → Prop
  | none => ¬ HasFreeTranslates x
  | some (L, h) => HasFreeTranslates x ∧ TwoSidedNormal L ∧ h ≠ 0 ∧ test L h ∧
      ¬ HasCofinalLevelDisagreements x L h

def defectiveArrays {d : ℕ} (test : MarkTest d) : Set (Quadrant d → Bool) :=
  {x | ∃ i, markDefect test x i}

theorem markDefect_commonFuture {d : ℕ} (test : MarkTest d) {x y : Quadrant d → Bool}
    (h : CommonFuture x y) (i : MarkDefectIndex d) :
    markDefect test x i ↔ markDefect test y i := by
  cases i with
  | none => exact not_congr (free_of_commonFuture_iff h)
  | some pair =>
    rcases pair with ⟨L, t⟩
    simp only [markDefect, free_of_commonFuture_iff h,
      hasCofinalLevelDisagreements_commonFuture_iff L t h]

theorem measurableSet_markDefect {d : ℕ} (test : MarkTest d) (i : MarkDefectIndex d) :
    MeasurableSet {x | markDefect test x i} := by
  cases i with
  | none => exact (measurableSet_hasFreeTranslates (A := Bool)).compl
  | some pair =>
    rcases pair with ⟨L, h⟩
    exact (measurableSet_hasFreeTranslates (A := Bool)).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_hasCofinalLevelDisagreements (A := Bool) L h).compl)))

theorem measurableSet_defectiveArrays {d : ℕ} (test : MarkTest d) :
    MeasurableSet (defectiveArrays test) := by
  rw [show defectiveArrays test = ⋃ i : MarkDefectIndex d, {x | markDefect test x i} by
    ext x
    simp [defectiveArrays]]
  exact MeasurableSet.iUnion (measurableSet_markDefect test)

theorem residual_defective_iff {d : ℕ} (x : Quadrant d → Bool) :
    x ∈ defectiveArrays (fun L h => NormalValue L h = 0) ↔
      ¬ (HasFreeTranslates x ∧ HasResidualDisagreements x) := by
  classical
  change (∃ i, markDefect (fun L h => NormalValue L h = 0) x i) ↔ _
  by_cases hfree : HasFreeTranslates x
  · simp only [hfree, true_and]
    constructor
    · rintro ⟨i, hi⟩ hr
      cases i with
      | none => exact hi hfree
      | some p =>
        rcases p with ⟨L, h⟩
        exact hi.2.2.2.2 (hr L hi.2.1 h hi.2.2.1 hi.2.2.2.1)
    · intro hr
      unfold HasResidualDisagreements at hr
      push_neg at hr
      obtain ⟨L, hL, h, hn, hz, hnC⟩ := hr
      exact ⟨some (L, h), hfree, hL, hn, hz, hnC⟩
  · exact ⟨fun _ h => hfree h.1, fun _ => ⟨none, hfree⟩⟩

theorem strong_defective_iff {d : ℕ} (hd : 2 ≤ d) (x : Quadrant d → Bool) :
    x ∈ defectiveArrays (fun _ _ => True) ↔ ¬ HasStrongResidualDisagreements x := by
  classical
  change (∃ i, markDefect (fun _ _ => True) x i) ↔ _
  by_cases hfree : HasFreeTranslates x
  · constructor
    · rintro ⟨i, hi⟩ hr
      cases i with
      | none => exact hi hfree
      | some p =>
        rcases p with ⟨L, h⟩
        exact hi.2.2.2.2 (hr L hi.2.1 h hi.2.2.1)
    · intro hr
      unfold HasStrongResidualDisagreements at hr
      push_neg at hr
      obtain ⟨L, hL, h, hn, hnC⟩ := hr
      exact ⟨some (L, h), hfree, hL, hn, True.intro, hnC⟩
  · exact ⟨fun _ h => hfree (strongResidual_free hd h), fun _ => ⟨none, hfree⟩⟩

abbrev FailedLevelArray {d : ℕ} (L h : Fin d → ℤ) :=
  {x : Quadrant d → Bool // HasFreeTranslates x ∧ ¬ HasCofinalLevelDisagreements x L h}

def FailedLevelRel {d : ℕ} (L h : Fin d → ℤ) (x y : FailedLevelArray L h) : Prop :=
  CommonFuture x.val y.val


/-- Reduction of the complement by its first failing affine-level test.
The level-reduction theorem is needed only on the free branches. -/
theorem defectiveArrays_reduce {D : ℕ} (hD : 2 ≤ D) (test : MarkTest D)
    (plane : ∀ L h : Fin D → ℤ, TwoSidedNormal L → h ≠ 0 →
      BorelReducible (FailedLevelRel L h) (ShiftRel (D - 1) Cantor)) :
    BorelReducible (fun x y : defectiveArrays test => CommonFuture x.val y.val)
      (ShiftRel (D - 1) Cantor) := by
  classical
  let X := defectiveArrays test
  let I := MarkDefectIndex D
  letI : Encodable I := Encodable.ofCountable I
  let pick (x : X) (n : ℕ) : Prop :=
    ∃ q : I, (Encodable.decode n : Option I) = some q ∧ markDefect test x.val q
  have exist (x : X) : ∃ n, pick x n := by
    obtain ⟨q, hq⟩ := x.property
    exact ⟨Encodable.encode q, q, Encodable.encodek q, hq⟩
  let index (x : X) := Nat.find (exist x)
  have hm : Measurable index := by
    refine measurable_find exist fun n => ?_
    cases h : (Encodable.decode n : Option I) with
    | none =>
      simpa [pick, h] using (MeasurableSet.empty : MeasurableSet (∅ : Set X))
    | some q =>
      simpa [pick, h] using (measurableSet_markDefect test q).preimage
        (measurable_subtype_coe : Measurable (Subtype.val : X → _))
  refine countable_partition_to_cantorShift index hm ?_ ?_
  · intro x y h
    refine least_index_eq_of_iff (exist x) (exist y) fun n => ?_
    change (∃ q, (Encodable.decode n : Option I) = some q ∧ markDefect test x.val q) ↔
      (∃ q, (Encodable.decode n : Option I) = some q ∧ markDefect test y.val q)
    exact exists_congr fun q => and_congr_right fun _ => markDefect_commonFuture test h q
  · intro n
    let S := {x : X // index x = n}
    have spec (x : X) (k : ℕ) (hk : index x = k) : pick x k :=
      hk ▸ Nat.find_spec (exist x)
    have hpick (x : S) : pick x.val n := spec x.val n x.property
    have valMeas : Measurable (fun x : S => x.val.val) :=
      measurable_subtype_coe.comp measurable_subtype_coe
    cases hdec : (Encodable.decode n : Option I) with
    | none =>
      exact ⟨fun _ => fun _ _ => false, measurable_const, fun x _ =>
        (by simpa [pick, hdec] using hpick x : False).elim⟩
    | some q =>
      have condition (x : S) : markDefect test x.val.val q := by
        simpa [pick, hdec] using hpick x
      cases q with
      | none =>
        let f (x : S) : NonfreeArray D Bool := ⟨x.val.val, condition x⟩
        have h : BorelReducible (fun x y : S => CommonFuture x.val.val y.val)
            (NonfreeRel D Bool) := ⟨f, valMeas.subtype_mk, fun _ _ => Iff.rfl⟩
        exact h.trans ((freeReplacement Bool).2 D hD)
      | some pair =>
        obtain ⟨L, h⟩ := pair
        by_cases both : TwoSidedNormal L ∧ h ≠ 0
        · let f (x : S) : FailedLevelArray L h := ⟨x.val.val,
            (condition x).1, (condition x).2.2.2.2⟩
          have hf : BorelReducible (fun x y : S => CommonFuture x.val.val y.val)
              (FailedLevelRel L h) := ⟨f, valMeas.subtype_mk, fun _ _ => Iff.rfl⟩
          exact hf.trans (plane L h both.1 both.2)
        · exact ⟨fun _ => fun _ _ => false, measurable_const, fun x _ =>
            (both ⟨(condition x).2.1, (condition x).2.2.1⟩).elim⟩

theorem residualDisjointSum_of_levelReduction (d : ℕ) (hd : 2 ≤ d)
    (plane : ∀ L h : Fin (d + 1) → ℤ, TwoSidedNormal L → h ≠ 0 →
      BorelReducible (FailedLevelRel L h) (ShiftRel d Cantor)) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) := by
  let test : MarkTest (d + 1) := fun L h => NormalValue L h = 0
  let P := defectiveArrays test
  have hp : MeasurableSet P := measurableSet_defectiveArrays test
  have inv (x y : Quadrant (d + 1) → Bool) (h : ShiftRel (d + 1) Bool x y) :
      x ∈ P ↔ y ∈ P :=
    exists_congr (markDefect_commonFuture test h)
  have left : BorelReducible (fun x y : P => CommonFuture x.val y.val) (ShiftRel d Cantor) :=
    defectiveArrays_reduce (by omega) test plane
  have right : BorelReducible (fun x y : (Pᶜ : Set _) => CommonFuture x.val y.val)
      (ResidualRel (d + 1)) := by
    let f (x : (Pᶜ : Set _)) : ResidualArray (d + 1) := ⟨x.val, Classical.not_not.mp
      (fun hf => x.property ((residual_defective_iff x.val).mpr hf))⟩
    exact ⟨f, measurable_subtype_coe.subtype_mk, fun _ _ => Iff.rfl⟩
  refine ⟨(borelReducible_complement_split _ P hp inv).trans (borelReducible_sum_map left right), ?_⟩
  have after : BorelReducible (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) :=
    borelReducible_from_subtype _ _
  exact (borelReducible_sum_map (cantorShift_to_successorBinary d) after).trans
    (binaryShift_absorbs_sum (Fin.last d))

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.ResidualDefects

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsHyperplane
section
                                       
                                                   
                                                  

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def integralNormalMap {d : ℕ} (L : Fin d → ℤ) : (Fin d → ℤ) →ₗ[ℤ] ℤ where
  toFun := NormalValue L
  map_add' := normalValue_add L
  map_smul' k x := normalValue_mul L x k

theorem integralNormalMap_single {d : ℕ} (L : Fin d → ℤ) (i : Fin d) :
    integralNormalMap L (Pi.single i 1) = L i := by
  classical
  change ∑ j, L j * (Pi.single i (1 : ℤ) : Fin d → ℤ) j = L i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem integralNormal_ker_finrank {d : ℕ} {L : Fin d → ℤ} (hL : TwoSidedNormal L) :
    Module.finrank ℤ (integralNormalMap L).ker = d - 1 := by
  let f := integralNormalMap L
  letI : Module.Finite ℤ (Fin d → ℤ) := Module.Finite.of_basis (Pi.basisFun ℤ (Fin d))
  letI : Module.Finite ℤ f.ker := Module.Finite.of_fg (IsNoetherian.noetherian f.ker)
  letI : Module.Finite ℤ f.range := Module.Finite.of_surjective f.rangeRestrict (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  have hnontr : f.range ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hL.1
    intro h
    have hmem : f (Pi.single i 1) ∈ f.range := ⟨_, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    rw [show f (Pi.single i 1) = L i from integralNormalMap_single L i] at hmem
    omega
  letI : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.mpr hnontr
  have hrPos : 0 < Module.finrank ℤ f.range := Module.finrank_pos
  have hrLe : Module.finrank ℤ f.range ≤ 1 := by
    rw [← Module.finrank_self ℤ]
    exact LinearMap.finrank_le_finrank_of_injective (f := f.range.subtype) Subtype.val_injective
  have eq := congrArg Cardinal.toNat f.rank_range_add_rank_ker
  rw [Cardinal.toNat_add (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)] at eq
  change Module.finrank ℤ f.range + Module.finrank ℤ f.ker =
    Module.finrank ℤ (Fin d → ℤ) at eq
  rw [Module.finrank_fin_fun] at eq
  change Module.finrank ℤ f.ker = d - 1
  omega

theorem additiveMap_integralSite_sum {r : ℕ} {G : Type*} [AddCommMonoid G]
    (e : (Fin r → ℤ) →+ G) (q : Quadrant r) :
    e (integralSite q) = ∑ j, q j • e (Pi.single j 1) := by
  classical
  have he : integralSite q = ∑ j : Fin r, q j • Pi.single j (1 : ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single (integralSite q)]
    congr 1
    funext j v
    by_cases hv : v = j
    · subst v
      simp [integralSite]
    · simp [hv]
  conv_lhs => rw [he]
  rw [map_sum]
  simp only [map_nsmul]

/-- The positive orthant in the kernel of a mixed-sign form contains a full integral basis. -/
theorem exists_positive_hyperplane_basis {d : ℕ} {L : Fin d → ℤ} (hL : TwoSidedNormal L) :
    ∃ e : (Fin (d - 1) → ℤ) ≃+ (integralNormalMap L).ker,
      ∀ j i, 0 < (e (Pi.single j 1)).val i := by
  classical
  let K := (integralNormalMap L).ker
  obtain ⟨r, b⟩ := K.basisOfPid (Pi.basisFun ℤ (Fin d))
  have hr : r = d - 1 := by
    have h := Module.finrank_eq_card_basis b
    change Module.finrank ℤ (integralNormalMap L).ker = Fintype.card (Fin r) at h
    rw [integralNormal_ker_finrank hL, Fintype.card_fin] at h
    exact h.symm
  subst r
  let b₀ : (Fin (d - 1) → ℤ) ≃+ K := b.equivFun.symm.toAddEquiv
  obtain ⟨p, hp, hpKer⟩ := twoSidedNormal_positive_ray hL
  let w : K := ⟨integralSite p, hpKer⟩
  have hw : b₀.symm w ≠ 0 := by
    intro h
    have hwzero : w = 0 := b₀.symm.injective (h.trans b₀.symm.map_zero.symm)
    obtain ⟨i, _⟩ := hL.1
    have hi := congrArg (fun z : K => z.val i) hwzero
    change (p i : ℤ) = 0 at hi
    have := hp i
    omega
  obtain ⟨e, j₀, k, hk, he⟩ := exists_lattice_basis_axis (b₀.symm w) hw
  let e₀ := e.trans b₀
  have hew : w = k • e₀ (Pi.single j₀ 1) := by
    have h := congrArg b₀ he
    simpa only [AddEquiv.apply_symm_apply, map_nsmul, e₀, AddEquiv.trans_apply] using h
  have hpos (i : Fin d) : 0 < (e₀ (Pi.single j₀ 1)).val i := by
    have h := congrArg (fun z : K => z.val i) hew
    change (p i : ℤ) = (k : ℤ) * (e₀ (Pi.single j₀ 1)).val i at h
    have hpi : (0 : ℤ) < (p i : ℤ) := by exact_mod_cast hp i
    have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    by_contra! hi
    have := mul_nonpos_of_nonneg_of_nonpos hk'.le hi
    omega
  let sizes (ji : Fin (d - 1) × Fin d) : ℕ := ((e₀ (Pi.single ji.1 1)).val ji.2).natAbs
  let C := Finset.univ.sup sizes + 1
  let f := (latticeShearEquiv j₀ C).trans e₀
  refine ⟨f, ?_⟩
  intro j i
  by_cases h : j = j₀
  · subst j
    simpa only [f, AddEquiv.trans_apply, latticeShearEquiv_single_same] using hpos i
  · change 0 < (e₀ (latticeShearEquiv j₀ C (Pi.single j 1))).val i
    rw [latticeShearEquiv_single_other _ _ _ h, map_add, map_zsmul]
    change 0 < (e₀ (Pi.single j 1)).val i + (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i
    have hsize : sizes (j, i) ≤ (Finset.univ : Finset (Fin (d - 1) × Fin d)).sup sizes :=
      Finset.le_sup (f := sizes) (Finset.mem_univ (j, i))
    have ha : ((e₀ (Pi.single j 1)).val i).natAbs < C := Nat.lt_succ_of_le hsize
    have hterm : (C : ℤ) ≤ (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i := by
      have hi := hpos i
      calc
        (C : ℤ) = (C : ℤ) * 1 := (mul_one _).symm
        _ ≤ (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsHyperplane

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarkedSelection
section
                                       
                                        

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- The marks of two matching states agree at all sufficiently deep matching sites. -/
def LateMarkCorrespondence {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (S : Set X) (M : X → Quadrant d → Prop) : Prop :=
  ∀ (x y : S) (a b : Quadrant d), a +ᵥ x.val = b +ᵥ y.val →
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ i, n ≤ u i) → (M x.val (a + u) ↔ M y.val (b + u))

theorem lex_site_add_lt_iff {d : ℕ} (a u v : Quadrant d) :
    toLex (a + u) < toLex (a + v) ↔ toLex u < toLex v := by
  change (∃ i, (∀ j, j < i → a j + u j = a j + v j) ∧ a i + u i < a i + v i) ↔
    (∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i)
  constructor
  · rintro ⟨i, h, hi⟩
    exact ⟨i, fun j hj => Nat.add_left_cancel (h j hj), Nat.add_lt_add_iff_left.mp hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨i, fun j hj => congrArg (a j + ·) (h j hj), Nat.add_lt_add_iff_left.mpr hi⟩

theorem lex_site_add_le_iff {d : ℕ} (a u v : Quadrant d) :
    toLex (a + u) ≤ toLex (a + v) ↔ toLex u ≤ toLex v := by
  simp only [← not_lt]
  exact not_congr (lex_site_add_lt_iff a v u)

theorem markedThresholds_match {d r : ℕ} (Q : (Fin d → ℤ) →+ (Fin r → ℤ))
    (a b : Quadrant d) (α β : Quadrant r)
    (h : cropDifference α β = Q (cropDifference a b))
    (q : Quadrant r) (u : Quadrant d) :
    integralSite (q + α) ≤ Q (integralSite (a + u)) ↔
      integralSite (q + β) ≤ Q (integralSite (b + u)) := by
  rw [signedCrop_eq_sub, signedCrop_eq_sub, map_sub] at h
  simp only [integralSite_add, map_add]
  constructor <;> intro hle i
  all_goals
    have hi := congrFun h i
    have hp := hle i
    simp only [Pi.sub_apply] at hi
    simp only [Pi.add_apply] at hp ⊢
    omega

/-- The least candidate at each threshold gives a Borel common-future reduction. -/
theorem markedSelection_reduces {d r : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant d → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (Q : (Fin d → ℤ) →+ (Fin r → ℤ))
    (hEnough : ∀ (x : S) (q : Quadrant r), ∃ u : Quadrant d,
      M x.val u ∧ integralSite q ≤ Q (integralSite u))
    (hDepth : ∀ (x : S) (n : ℕ), ∃ m : ℕ, ∀ u : Quadrant d,
      M x.val u → (∀ j, (m : ℤ) ≤ Q (integralSite u) j) → ∀ i, n ≤ u i) :
    BorelReducible (fun x y : S => ActionRel (d := d) x.val y.val) (ShiftRel r Cantor) := by
  classical
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let candidate (x : S) (q : Quadrant r) (u : Quadrant d) :=
    M x.val u ∧ integralSite q ≤ Q (integralSite u)
  have candMeas (q : Quadrant r) (u : Quadrant d) :
      MeasurableSet {x : S | candidate x q u} :=
    ((hM u).preimage measurable_subtype_coe).inter (MeasurableSet.const _)
  let candidates (x : S) (q : Quadrant r) : Set (Lex (Quadrant d)) := {u | candidate x q (ofLex u)}
  have hnz (x : S) (q : Quadrant r) : (candidates x q).Nonempty := hEnough x q
  let selected (x : S) (q : Quadrant r) : Quadrant d :=
    ofLex (wellFounded_lt.min (candidates x q) (hnz x q))
  have selected_mem (x : S) (q : Quadrant r) : candidate x q (selected x q) :=
    wellFounded_lt.min_mem (candidates x q) (hnz x q)
  have selected_le (x : S) (q : Quadrant r) (u : Quadrant d) (hu : candidate x q u) :
      toLex (selected x q) ≤ toLex u := by
    apply le_of_not_gt
    exact wellFounded_lt.not_lt_min (candidates x q)
      (show toLex u ∈ candidates x q from hu)
  have selected_iff (x : S) (q : Quadrant r) (u : Quadrant d) :
      selected x q = u ↔ candidate x q u ∧
        ∀ v : Quadrant d, toLex v < toLex u → ¬ candidate x q v := by
    constructor
    · rintro rfl
      exact ⟨selected_mem x q, fun v hv hvc => not_lt_of_ge (selected_le x q v hvc) hv⟩
    · rintro ⟨hu, hv⟩
      apply le_antisymm (α := Lex (Quadrant d)) (selected_le x q u hu)
        (le_of_not_gt fun hs => hv (selected x q) hs (selected_mem x q))
  have selected_measure (q : Quadrant r) (u : Quadrant d) :
      MeasurableSet {x : S | selected x q = u} := by
    rw [show {x : S | selected x q = u} =
        {x | candidate x q u} ∩
          ⋂ v : Quadrant d, {x | toLex v < toLex u → ¬ candidate x q v} by
      ext x
      simpa only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter] using selected_iff x q u]
    refine (candMeas q u).inter (MeasurableSet.iInter fun v => ?_)
    by_cases hv : toLex v < toLex u
    · simpa only [hv, true_implies] using (candMeas q v).compl
    · simpa only [hv, false_implies] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set S))
  let name (x : S) (q : Quadrant r) := code (selected x q +ᵥ x.val)
  have hname : Measurable name := by
    apply measurable_pi_lambda
    intro q B hB
    rw [show (fun x : S => name x q) ⁻¹' B =
        ⋃ u : Quadrant d, {x | selected x q = u} ∩
          (fun x : S => code (u +ᵥ x.val)) ⁻¹' B by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hx
        exact ⟨selected x q, rfl, hx⟩
      · rintro ⟨u, hu, hx⟩
        simpa only [name, hu] using hx]
    exact MeasurableSet.iUnion fun u =>
      (selected_measure q u).inter
        ((hcode.comp ((hT u).comp measurable_subtype_coe)) hB)
  refine ⟨name, hname, ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨n, hlate⟩ := hAgree x y a b hab
    obtain ⟨Na, hNa⟩ := exists_diagonal_bound a
    obtain ⟨Nb, hNb⟩ := exists_diagonal_bound b
    obtain ⟨ma, hma⟩ := hDepth x (Na + n)
    obtain ⟨mb, hmb⟩ := hDepth y (Nb + n)
    let z := Q (cropDifference a b)
    let k := periodDiagonal r (max ma mb)
    let α := periodPositivePart z + k
    let β := periodNegativePart z + k
    have hz : cropDifference α β = z := by
      simp [α, β, signedCrop_add, signedCrop_positive_negative]
    refine ⟨α, β, ?_⟩
    funext q
    have matchCand (w : Quadrant d) (hw : ∀ i, n ≤ w i) :
        candidate x (q + α) (a + w) ↔ candidate y (q + β) (b + w) :=
      and_congr (hlate w hw) (markedThresholds_match Q a b α β hz q w)
    have ux := selected_mem x (q + α)
    have uy := selected_mem y (q + β)
    have hux := hma _ ux.1 (fun j => by
      have hp := ux.2 j
      change ((q j + ((periodPositivePart z) j + max ma mb) : ℕ) : ℤ) ≤
        Q (integralSite (selected x (q + α))) j at hp
      omega)
    have huy := hmb _ uy.1 (fun j => by
      have hp := uy.2 j
      change ((q j + ((periodNegativePart z) j + max ma mb) : ℕ) : ℤ) ≤
        Q (integralSite (selected y (q + β))) j at hp
      omega)
    let u := selected x (q + α) - a
    let v := selected y (q + β) - b
    have hu (i : Fin d) : n ≤ u i := by
      change n ≤ selected x (q + α) i - a i
      have := hux i
      have := hNa i
      omega
    have hv (i : Fin d) : n ≤ v i := by
      change n ≤ selected y (q + β) i - b i
      have := huy i
      have := hNb i
      omega
    have hxu : a + u = selected x (q + α) := quadrant_add_sub_of_le (fun i =>
      (hNa i).trans (Nat.le_trans (Nat.le_add_right _ _) (hux i)))
    have hyv : b + v = selected y (q + β) := quadrant_add_sub_of_le (fun i =>
      (hNb i).trans (Nat.le_trans (Nat.le_add_right _ _) (huy i)))
    have hyu : candidate y (q + β) (b + u) := (matchCand u hu).mp (hxu.symm ▸ ux)
    have hxv : candidate x (q + α) (a + v) := (matchCand v hv).mpr (hyv.symm ▸ uy)
    have h₁ := selected_le x (q + α) (a + v) hxv
    have h₂ := selected_le y (q + β) (b + u) hyu
    rw [← hxu] at h₁
    rw [← hyv] at h₂
    have hvuLex : toLex v = toLex u :=
      le_antisymm ((lex_site_add_le_iff b v u).mp h₂) ((lex_site_add_le_iff a u v).mp h₁)
    have hvu : v = u := congrArg ofLex hvuLex
    change name x (q + α) = name y (q + β)
    apply congrArg code
    rw [← hxu, ← hyv, hvu, add_comm a u, add_comm b u, add_vadd, add_vadd, hab]
  · rintro ⟨a, b, hab⟩
    have he : name x a = name y b := by
      simpa only [forward, zero_add] using congrFun hab 0
    exact ⟨selected x a, selected y b, hinj he⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarkedSelection

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarkedBounds
section
                                             
                                     
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def siteNormal {d : ℕ} (L : Fin d → ℤ) (a : Quadrant d) : ℤ :=
  NormalValue L (integralSite a)

@[simp] theorem siteNormal_add {d : ℕ} (L : Fin d → ℤ) (a b : Quadrant d) :
    siteNormal L (a + b) = siteNormal L a + siteNormal L b := by
  rw [siteNormal, integralSite_add, normalValue_add]
  rfl

theorem isCofinal_late_congr {d : ℕ} {A B : Quadrant d → Prop}
    (a b : Quadrant d) (n : ℕ)
    (h : ∀ u : Quadrant d, (∀ i, n ≤ u i) → (A (a + u) ↔ B (b + u))) :
    IsCofinal A ↔ IsCofinal B := by
  refine (isCofinal_add_iff a A).symm.trans ((?_ : (IsCofinal fun u => A (a + u)) ↔ (IsCofinal fun u => B (b + u))).trans (isCofinal_add_iff b B))
  constructor <;> intro hc m
  · obtain ⟨u, hu, hA⟩ := hc (max n m)
    exact ⟨u, fun i => (le_max_right n m).trans (hu i),
      (h u fun i => (le_max_left n m).trans (hu i)).mp hA⟩
  · obtain ⟨u, hu, hB⟩ := hc (max n m)
    exact ⟨u, fun i => (le_max_right n m).trans (hu i),
      (h u fun i => (le_max_left n m).trans (hu i)).mpr hB⟩

theorem isCofinal_mono {d : ℕ} {A B : Quadrant d → Prop} (hA : IsCofinal A)
    (h : ∀ u, A u → B u) : IsCofinal B := by
  intro n
  obtain ⟨u, hu, hAu⟩ := hA n
  exact ⟨u, hu, h u hAu⟩

theorem not_isCofinal_iff {d : ℕ} (P : Quadrant d → Prop) :
    ¬ IsCofinal P ↔ ∃ n, ∀ u, (∀ i, n ≤ u i) → ¬ P u := by
  classical
  unfold IsCofinal
  simp only [not_forall, not_exists, not_and]

def MarksAbove {d : ℕ} {X : Type u} (M : X → Quadrant d → Prop)
    (L : Fin d → ℤ) (x : X) (m : ℤ) : Prop :=
  IsCofinal fun u => M x u ∧ m ≤ siteNormal L u

theorem marksAbove_down {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {m n : ℤ} (hmn : m ≤ n) (h : MarksAbove M L x n) :
    MarksAbove M L x m :=
  isCofinal_mono h fun _ h => ⟨h.1, hmn.trans h.2⟩

theorem measurableSet_marksAbove {d : ℕ} {X : Type u} [MeasurableSpace X]
    {M : X → Quadrant d → Prop} (hM : ∀ u, MeasurableSet {x : X | M x u})
    (L : Fin d → ℤ) (m : ℤ) : MeasurableSet {x : X | MarksAbove M L x m} :=
  measurableSet_isCofinal fun u => (hM u).inter (MeasurableSet.const _)

theorem marksAbove_congr {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (x y : S) (a b : Quadrant d) (he : a +ᵥ x.val = b +ᵥ y.val) (m : ℤ) :
    MarksAbove M L x.val m ↔ MarksAbove M L y.val (m - (siteNormal L a - siteNormal L b)) := by
  obtain ⟨n, hn⟩ := hm x y a b he
  apply isCofinal_late_congr a b n
  intro u hu
  refine and_congr (hn u hu) ?_
  rw [siteNormal_add, siteNormal_add]
  omega

def FiniteMarksLevel {d : ℕ} {X : Type u} (M : X → Quadrant d → Prop)
    (L : Fin d → ℤ) (x : X) (m : ℤ) : Prop :=
  MarksAbove M L x m ∧ ¬ MarksAbove M L x (m + 1)

theorem finiteMarksLevel_unique {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {a b : ℤ}
    (ha : FiniteMarksLevel M L x a) (hb : FiniteMarksLevel M L x b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ha.2 (marksAbove_down (by omega) hb.1)
  · exact hb.2 (marksAbove_down (by omega) ha.1)

theorem finiteMarksLevel_exists {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} (habove : ∃ m, MarksAbove M L x m)
    (hbounded : ¬ ∀ m, MarksAbove M L x m) :
    ∃ m, FiniteMarksLevel M L x m := by
  classical
  obtain ⟨c, hc⟩ := not_forall.mp hbounded
  have bound (m : ℤ) (hm : MarksAbove M L x m) : m ≤ c := by
    by_contra! h
    exact hc (marksAbove_down h.le hm)
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd ⟨c, bound⟩ habove
  exact ⟨m, hm, fun h => by have := hmax _ h; omega⟩

theorem finiteMarksLevel_attains {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {m : ℤ} (hm : FiniteMarksLevel M L x m) :
    ∃ u : Quadrant d, M x u ∧ siteNormal L u = m := by
  obtain ⟨n, hn⟩ := (not_isCofinal_iff _).mp hm.2
  obtain ⟨u, hu, hM, hLo⟩ := hm.1 n
  have hHi : ¬ m + 1 ≤ siteNormal L u := fun h => hn u hu ⟨hM, h⟩
  exact ⟨u, hM, by omega⟩

theorem finiteMarksLevel_congr {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (x y : S) (a b : Quadrant d) (he : a +ᵥ x.val = b +ᵥ y.val) (m : ℤ) :
    FiniteMarksLevel M L x.val m ↔
      FiniteMarksLevel M L y.val (m - (siteNormal L a - siteNormal L b)) := by
  unfold FiniteMarksLevel
  rw [marksAbove_congr hm L x y a b he m, marksAbove_congr hm L x y a b he (m + 1)]
  rw [show (m + 1) - (siteNormal L a - siteNormal L b) = m - (siteNormal L a - siteNormal L b) + 1 by omega]

theorem lateMark_mono {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S T : Set X} (hTS : T ⊆ S) {M : X → Quadrant d → Prop}
    (h : LateMarkCorrespondence S M) : LateMarkCorrespondence T M :=
  fun x y a b he => h ⟨x.val, hTS x.property⟩ ⟨y.val, hTS y.property⟩ a b he

theorem lateMark_eventual_filter {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (h : LateMarkCorrespondence S M)
    {P : Quadrant d → Prop}
    (hP : ∀ x : S, ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → M x.val u → P u) :
    LateMarkCorrespondence S (fun x u => M x u ∧ P u) := by
  intro x y a b he
  obtain ⟨n, hn⟩ := h x y a b he
  obtain ⟨nx, hnx⟩ := hP x
  obtain ⟨ny, hny⟩ := hP y
  refine ⟨max (max n nx) ny, ?_⟩
  intro u hu
  have heq := hn u (fun i => by have := hu i; omega)
  have hx : ∀ i, nx ≤ (a + u) i := fun i => by
    have := hu i
    change nx ≤ a i + u i
    omega
  have hy : ∀ i, ny ≤ (b + u) i := fun i => by
    have := hu i
    change ny ≤ b i + u i
    omega
  exact ⟨fun h => ⟨heq.mp h.1, hny _ hy (heq.mp h.1)⟩,
    fun h => ⟨heq.mpr h.1, hnx _ hx (heq.mpr h.1)⟩⟩

theorem cofinal_eventual_filter {d : ℕ} {M P : Quadrant d → Prop} (h : IsCofinal M)
    (hP : ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → M u → P u) :
    IsCofinal (fun u => M u ∧ P u) := by
  obtain ⟨n, hn⟩ := hP
  intro m
  obtain ⟨u, hu, hM⟩ := h (max n m)
  exact ⟨u, fun i => (le_max_right n m).trans (hu i), hM,
    hn u (fun i => (le_max_left n m).trans (hu i)) hM⟩

/-- Glue two invariant pieces into one shift using a constant binary tag in each letter. -/
theorem borelReducible_invariant_split {X : Type u} [MeasurableSpace X]
    (E : X → X → Prop) (S T : Set X) (hT : MeasurableSet T) (r : ℕ)
    (hInv : ∀ (x y : S), E x.val y.val → (x.val ∈ T ↔ y.val ∈ T))
    (hLeft : BorelReducible (fun x y : ↥(S ∩ T) => E x.val y.val) (ShiftRel r Cantor))
    (hRight : BorelReducible (fun x y : ↥(S ∩ Tᶜ) => E x.val y.val) (ShiftRel r Cantor)) :
    BorelReducible (fun x y : S => E x.val y.val) (ShiftRel r Cantor) := by
  classical
  obtain ⟨f, hf, hrel⟩ := hLeft
  obtain ⟨g, hg, hger⟩ := hRight
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (Bool × Cantor × Quadrant r)
  let lhs := fun x : ↥(S ∩ T) => periodPad le_rfl code true (f x)
  let rhs := fun x : ↥(S ∩ Tᶜ) => periodPad le_rfl code false (g x)
  let h (x : S) := if p : x.val ∈ T then lhs ⟨x.val, x.property, p⟩
    else rhs ⟨x.val, x.property, p⟩
  have hL : Measurable lhs := (measurable_periodPad hcode true).comp hf
  have hR : Measurable rhs := (measurable_periodPad hcode false).comp hg
  refine ⟨h, ?_, ?_⟩
  · let T' : Set S := Subtype.val ⁻¹' T
    let f' (x : T') := lhs ⟨x.val.val, x.val.property, x.property⟩
    let g' (x : ↥(T'ᶜ)) := rhs ⟨x.val.val, x.val.property, x.property⟩
    have hf' : Measurable f' :=
      hL.comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hg' : Measurable g' :=
      hR.comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hT' : MeasurableSet T' := hT.preimage measurable_subtype_coe
    exact Measurable.dite hf' hg' hT'
  · intro x y
    by_cases hx : x.val ∈ T <;> by_cases hy : y.val ∈ T
    · simp only [h, dif_pos hx, dif_pos hy, lhs]
      exact (hrel ⟨x.val, x.property, hx⟩ ⟨y.val, y.property, hy⟩).trans
        (commonFuture_periodPad_same (hrs := le_rfl) hinj true _ _)
    · simp only [h, dif_pos hx, dif_neg hy, lhs, rhs]
      exact ⟨fun he => False.elim (hy ((hInv x y he).mp hx)),
        fun he => Bool.noConfusion (periodPad_tags_of_commonFuture hinj he)⟩
    · simp only [h, dif_neg hx, dif_pos hy, lhs, rhs]
      exact ⟨fun he => False.elim (hx ((hInv x y he).mpr hy)),
        fun he => Bool.noConfusion (periodPad_tags_of_commonFuture hinj he)⟩
    · simp only [h, dif_neg hx, dif_neg hy, rhs]
      exact (hger ⟨x.val, x.property, hx⟩ ⟨y.val, y.property, hy⟩).trans
        (commonFuture_periodPad_same (hrs := le_rfl) hinj false _ _)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarkedBounds

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarkedFinite
section
                                        
                                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- Equal lags and enough physical depth let a short witness be padded. -/
theorem action_equal_of_signedCrop {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {x y : X} {a b c e : Quadrant d} (h : a +ᵥ x = b +ᵥ y) (hac : a ≤ c)
    (hc : cropDifference c e = cropDifference a b) : c +ᵥ x = e +ᵥ y := by
  let v := c - a
  have hcv : a + v = c := quadrant_add_sub_of_le hac
  have he : b + v = e := by
    have hlag := (signedCrop_eq_iff_add _ _ _ _).mp hc
    apply add_left_cancel (a := a)
    calc
      a + (b + v) = a + v + b := by abel
      _ = c + b := by rw [hcv]
      _ = a + e := hlag
  rw [← hcv, ← he, add_comm a v, add_comm b v, add_vadd, add_vadd, h]

theorem positiveIntegralMap_natural {d r : ℕ}
    (V : (Fin r → ℤ) →+ (Fin d → ℤ))
    (hV : ∀ j i, 0 ≤ V (Pi.single j 1) i) :
    ∃ v : Quadrant r →+ Quadrant d, ∀ q, integralSite (v q) = V (integralSite q) := by
  have hpos (q : Quadrant r) : ∀ i, 0 ≤ V (integralSite q) i := by
    intro i
    rw [additiveMap_integralSite_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => nsmul_nonneg (hV j i) _
  let v (q : Quadrant r) := periodPositivePart (V (integralSite q))
  have he (q : Quadrant r) : integralSite (v q) = V (integralSite q) :=
    integralSite_positivePart_of_nonneg (hpos q)
  refine ⟨{ toFun := v, map_zero' := ?_, map_add' := ?_ }, he⟩
  · apply integralSite_injective d
    simp only [integralSite_zero, he, map_zero]
  · intro a b
    apply integralSite_injective d
    simp only [integralSite_add, he, map_add]

/-- A finite upper boundary yields a Borel affine origin for the positive kernel basis. -/
theorem finiteMarkedLevel_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hd : 2 ≤ d) (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant d → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (hL : TwoSidedNormal L)
    (hFinite : ∀ x : S, ∃ m, FiniteMarksLevel M L x.val m) :
    BorelReducible (fun x y : S => ActionRel (d := d) x.val y.val) (ShiftRel (d - 1) Cantor) := by
  classical
  obtain ⟨e, he⟩ := exists_positive_hyperplane_basis hL
  let K := (integralNormalMap L).ker
  let V : (Fin (d - 1) → ℤ) →+ (Fin d → ℤ) := K.subtype.toAddMonoidHom.comp e.toAddMonoidHom
  obtain ⟨v, hv⟩ := positiveIntegralMap_natural V (fun j i => (he j i).le)
  let j₀ : Fin (d - 1) := ⟨0, by omega⟩
  let one : Quadrant (d - 1) := Pi.single j₀ (1 : ℕ)
  have hpos (i : Fin d) : 0 < v one i := by
    have h := congrFun (hv one) i
    change (v one i : ℤ) = (e (integralSite one)).val i at h
    rw [show integralSite one = Pi.single j₀ 1 from integralSite_single j₀] at h
    have hp : (0 : ℤ) < (v one i : ℤ) := by rw [h]; exact he j₀ i
    exact_mod_cast hp
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (Quadrant d)
  let good (n : ℕ) (x : S) := M x.val (enumerate n) ∧
      FiniteMarksLevel M L x.val (siteNormal L (enumerate n))
  have hex (x : S) : ∃ n, good n x := by
    obtain ⟨m, hm⟩ := hFinite x
    obtain ⟨a, ha, hm'⟩ := finiteMarksLevel_attains hm
    obtain ⟨n, rfl⟩ := henumerate a
    exact ⟨n, ha, by simpa only [hm'] using hm⟩
  let anchor (x : S) := enumerate (Nat.find (hex x))
  have anchor_spec (x : S) : FiniteMarksLevel M L x.val (siteNormal L (anchor x)) :=
    (Nat.find_spec (hex x)).2
  have hgood (n : ℕ) : MeasurableSet {x : S | good n x} :=
    ((hM _).inter ((measurableSet_marksAbove hM L _).inter
      (measurableSet_marksAbove hM L _).compl)).preimage measurable_subtype_coe
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let name (x : S) (q : Quadrant (d - 1)) := code ((anchor x + v q) +ᵥ x.val)
  have hname : Measurable name := by
    apply measurable_pi_lambda
    intro q
    refine Measurable.find
      (f := fun n (x : S) => code ((enumerate n + v q) +ᵥ x.val)) (p := good) ?_ hgood hex
    intro n
    exact hcode.comp ((hT (enumerate n + v q)).comp measurable_subtype_coe)
  refine ⟨name, hname, ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, hab⟩
    have levels : siteNormal L (anchor y) =
        siteNormal L (anchor x) - (siteNormal L a - siteNormal L b) :=
      finiteMarksLevel_unique (anchor_spec y)
        ((finiteMarksLevel_congr hm L x y a b hab _).mp (anchor_spec x))
    let diff := cropDifference a b - cropDifference (anchor x) (anchor y)
    have hdiff : diff ∈ K := by
      apply LinearMap.mem_ker.mpr
      change integralNormalMap L (cropDifference a b - cropDifference (anchor x) (anchor y)) = 0
      rw [signedCrop_eq_sub, signedCrop_eq_sub, map_sub, map_sub, map_sub]
      change (siteNormal L a - siteNormal L b) -
        (siteNormal L (anchor x) - siteNormal L (anchor y)) = 0
      omega
    let z := e.symm ⟨diff, hdiff⟩
    have hz : V z = diff := by
      change (e (e.symm ⟨diff, hdiff⟩)).val = diff
      rw [AddEquiv.apply_symm_apply]
    obtain ⟨n, hn⟩ := exists_diagonal_bound a
    let pad := n • one
    let α := periodPositivePart z + pad
    let β := periodNegativePart z + pad
    have hlag : cropDifference α β = z := by
      simp [α, β, signedCrop_add, signedCrop_positive_negative]
    have height (i : Fin d) : n ≤ v pad i := by
      change n ≤ v (n • one) i
      rw [map_nsmul]
      change n ≤ n * v one i
      exact Nat.le_mul_of_pos_right _ (hpos i)
    refine ⟨α, β, ?_⟩
    funext q
    change name x (q + α) = name y (q + β)
    apply congrArg code
    apply action_equal_of_signedCrop hab
    · intro i
      change a i ≤ (anchor x + v (q + α)) i
      rw [show q + α = q + periodPositivePart z + pad by rw [add_assoc], map_add]
      simp only [Pi.add_apply]
      have := hn i
      have := height i
      omega
    · rw [signedCrop_add]
      have hV (x y : Quadrant (d - 1)) :
          cropDifference (v x) (v y) = V (cropDifference x y) := by
        simp [signedCrop_eq_sub, hv, map_sub]
      rw [hV, signedCrop_add, signedCrop_same, zero_add, hlag, hz]
      change cropDifference (anchor x) (anchor y) +
        (cropDifference a b - cropDifference (anchor x) (anchor y)) = cropDifference a b
      abel
  · rintro ⟨a, b, hab⟩
    have hab' : name x a = name y b := by
      simpa only [forward, zero_add] using congrFun hab 0
    exact ⟨anchor x + v a, anchor y + v b, hinj hab'⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarkedFinite

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarkedArithmetic
section
                                          

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def normalDrop {d : ℕ} (i : Fin (d + 1)) :
    (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) where
  toFun v t := v (i.succAbove t)
  map_zero' := rfl
  map_add' _ _ := rfl

def normalReplace {d : ℕ} (i j : Fin (d + 1)) (L : Fin (d + 1) → ℤ) :
    (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) where
  toFun v t := if i.succAbove t = j then NormalValue L v else v (i.succAbove t)
  map_zero' := by
    funext t
    simp [NormalValue]
  map_add' a b := by
    funext t
    change (if i.succAbove t = j then NormalValue L (a + b) else (a + b) (i.succAbove t)) = _
    by_cases h : i.succAbove t = j
    · simp [h, normalValue_add, Pi.add_apply]
    · simp [h, Pi.add_apply]

theorem siteNormal_le_coordinate {d : ℕ} (L : Fin d → ℤ) (u : Quadrant d) (i : Fin d)
    (h : ∀ j, j ≠ i → L j ≤ 0) :
    siteNormal L u ≤ L i * (u i : ℤ) := by
  classical
  unfold siteNormal NormalValue
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have H : ∑ j ∈ Finset.univ.erase i, L j * integralSite u j ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (h j (Finset.mem_erase.mp hj).1) (show (0 : ℤ) ≤ (u j : ℤ) from Int.natCast_nonneg _)
  change _ + L i * (u i : ℤ) ≤ _
  linarith

theorem siteNormal_neg {d : ℕ} (L : Fin d → ℤ) (u : Quadrant d) :
    siteNormal (-L) u = -siteNormal L u := by
  unfold siteNormal NormalValue
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem siteNormal_add_forms {d : ℕ} (L K : Fin d → ℤ) (u : Quadrant d) :
    siteNormal (L + K) u = siteNormal L u + siteNormal K u := by
  unfold siteNormal NormalValue
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem siteNormal_mul_depth {c : ℤ} (hc : 0 < c) {n u : ℕ}
    (hm : ((c.toNat * n : ℕ) : ℤ) ≤ c * (u : ℤ)) : n ≤ u := by
  push_cast at hm
  rw [Int.toNat_of_nonneg hc.le] at hm
  exact_mod_cast (le_of_mul_le_mul_left hm hc)

def lowerNormal {d : ℕ} (L : Fin d → ℤ) (i j : Fin d) (p : Fin d) : ℤ :=
  if p = j then -L j else if p ≠ i ∧ 0 < L p then -L p else 0

theorem lowerNormal_le_coordinate {d : ℕ} (L : Fin d → ℤ) (i j : Fin d) (u : Quadrant d) :
    siteNormal (lowerNormal L i j) u ≤ (-L j) * (u j : ℤ) := by
  have h := siteNormal_le_coordinate (lowerNormal L i j) u j (fun k hk => by
    simp only [lowerNormal, if_neg hk]
    split <;> omega)
  simpa only [lowerNormal, if_pos rfl] using h

theorem lowerNormal_lt_coordinate {d : ℕ} (L : Fin d → ℤ) (i j : Fin d)
    (hij : i ≠ j) (u : Quadrant d) (hu : 0 < siteNormal L u) :
    siteNormal (lowerNormal L i j) u < L i * (u i : ℤ) := by
  have h := siteNormal_le_coordinate (lowerNormal L i j + L) u i (fun k hk => by
    change lowerNormal L i j k + L k ≤ 0
    by_cases e : k = j
    · subst k
      simp [lowerNormal]
    · simp only [lowerNormal, if_neg e, hk, true_and]
      split <;> omega)
  rw [siteNormal_add_forms] at h
  change _ ≤ (lowerNormal L i j i + L i) * (u i : ℤ) at h
  simp only [lowerNormal, if_neg hij, ne_eq, not_true_eq_false, false_and, if_false,
    zero_add] at h
  omega

theorem positiveNormal_single_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (i j : Fin (d + 1)) (hi : 0 < L i) (hj : L j < 0)
    (hOne : ∀ k, k ≠ i → L k ≤ 0) (hCof : ∀ x : S, IsCofinal (M x.val))
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  have hji : j ≠ i := fun e => by rw [e] at hj; omega
  apply markedSelection_reduces hT S M hM hAgree (normalDrop i)
  · intro x q
    obtain ⟨K, hK⟩ := exists_diagonal_bound q
    obtain ⟨u, hu, hm⟩ := hCof x K
    exact ⟨u, hm, fun t => by
      change (q t : ℤ) ≤ (u (i.succAbove t) : ℤ)
      exact_mod_cast (hK t).trans (hu (i.succAbove t))⟩
  · intro x n
    let m := max n ((L i).toNat * n)
    refine ⟨m, fun u hm hbound k => ?_⟩
    by_cases hki : k = i
    · subst k
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hji
      have hJ := hbound t
      change (m : ℤ) ≤ (u (i.succAbove t) : ℤ) at hJ
      rw [ht] at hJ
      have hProd : (u j : ℤ) ≤ (-L j) * (u j : ℤ) := by
        conv_lhs => rw [← one_mul (u j : ℤ)]
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have hRest : ∑ p ∈ Finset.univ.erase i, L p * (u p : ℤ) ≤ L j * (u j : ℤ) := by
        classical
        rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        have hsum : ∑ p ∈ (Finset.univ.erase i).erase j, L p * (u p : ℤ) ≤ 0 :=
          Finset.sum_nonpos fun p hp => mul_nonpos_of_nonpos_of_nonneg
            (hOne p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1) (by positivity)
        linarith
      have hpos := hPos x u hm
      change 0 < ∑ p, L p * (u p : ℤ) at hpos
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hpos
      have hI : (-L j) * (u j : ℤ) < L i * (u i : ℤ) := by
        simp only [neg_mul]
        omega
      apply siteNormal_mul_depth hi
      have hlow : (((L i).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
        exact_mod_cast (le_max_right n ((L i).toNat * n))
      omega
    · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hki
      have hK := hbound t
      change (m : ℤ) ≤ (u (i.succAbove t) : ℤ) at hK
      rw [ht] at hK
      have hmn : n ≤ m := le_max_left _ _
      omega

theorem positiveNormal_unbounded_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (i j : Fin (d + 1)) (hi : 0 < L i) (hj : L j < 0)
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u)
    (hUnbounded : ∀ (x : S) n, MarksAbove M (lowerNormal L i j) x.val n) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  have hij : i ≠ j := fun e => by rw [e] at hi; omega
  have hji := Ne.symm hij
  apply markedSelection_reduces hT S M hM hAgree (normalReplace i j (lowerNormal L i j))
  · intro x q
    obtain ⟨B, hB⟩ := exists_diagonal_bound q
    obtain ⟨u, hu, hm, hn⟩ := hUnbounded x (B : ℤ) B
    refine ⟨u, hm, fun t => ?_⟩
    change (q t : ℤ) ≤
      (if i.succAbove t = j then siteNormal (lowerNormal L i j) u else (u (i.succAbove t) : ℤ))
    have hcast : (q t : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB t
    split
    · exact hcast.trans hn
    · exact hcast.trans (by exact_mod_cast hu (i.succAbove t))
  · intro x n
    let m := max n (max ((L i).toNat * n) ((-L j).toNat * n))
    refine ⟨m, fun u hm hb k => ?_⟩
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hji
    have hq (s : Fin d) :
        (m : ℤ) ≤ (if i.succAbove s = j then siteNormal (lowerNormal L i j) u
          else (u (i.succAbove s) : ℤ)) := hb s
    have hnormal : (m : ℤ) ≤ siteNormal (lowerNormal L i j) u := by
      simpa only [ht, if_pos rfl] using hq t
    by_cases hki : k = i
    · subst k
      apply siteNormal_mul_depth hi
      have hlow : (((L i).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right n _)
      exact hlow.trans (hnormal.trans (lowerNormal_lt_coordinate L i j hij u (hPos x u hm)).le)
    · by_cases hkj : k = j
      · subst k
        apply siteNormal_mul_depth (neg_pos.mpr hj)
        have hlow : (((-L j).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
          exact_mod_cast (le_max_right _ _).trans (le_max_right n _)
        exact hlow.trans (hnormal.trans (lowerNormal_le_coordinate L i j u))
      · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hki
        have hOrd : (m : ℤ) ≤ (u k : ℤ) := by simpa only [hs, if_neg hkj] using hq s
        have hmn : n ≤ m := le_max_left _ _
        omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarkedArithmetic

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMissing
section
                                              

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def positiveNormalSupport {d : ℕ} (L : Fin d → ℤ) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < L i

@[simp] theorem mem_positiveNormalSupport {d : ℕ} {L : Fin d → ℤ} {i : Fin d} :
    i ∈ positiveNormalSupport L ↔ 0 < L i := by
  simp [positiveNormalSupport]

/-- A mixed-sign positive marking admits a reduction after eliminating one coordinate. -/
theorem positiveNormal_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hd : 2 ≤ d + 1)
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (hL : TwoSidedNormal L)
    (hCof : ∀ x : S, IsCofinal (M x.val))
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  classical
  let E := ActionRel (d := d + 1) (X := X)
  generalize hr : (positiveNormalSupport L).card = r
  induction r using Nat.strong_induction_on generalizing S M L with
  | h r ih =>
    obtain ⟨i, hi⟩ := hL.1
    obtain ⟨j, hj⟩ := hL.2
    have hij : i ≠ j := fun e => by rw [e] at hi; omega
    by_cases hOne : ∀ k, k ≠ i → L k ≤ 0
    · exact positiveNormal_single_reduces hT S M hM hAgree L i j hi hj hOne hCof hPos
    · push Not at hOne
      obtain ⟨k, hki, hk⟩ := hOne
      have hkj : k ≠ j := fun e => by rw [e] at hk; omega
      let K := lowerNormal L i j
      have hKj : 0 < K j := by simpa [K, lowerNormal] using hj
      have hKk : K k < 0 := by simp [K, lowerNormal, hkj, hki, hk]
      have hK : TwoSidedNormal K := ⟨⟨j, hKj⟩, ⟨k, hKk⟩⟩
      let U : Set X := {x | ∀ m : ℤ, MarksAbove M K x m}
      let B : Set X := {x | ∃ m : ℤ, MarksAbove M K x m}
      have hU : MeasurableSet U := by
        rw [show U = (⋂ m : ℤ, {x : X | MarksAbove M K x m}) by ext x; simp [U]]
        exact MeasurableSet.iInter (measurableSet_marksAbove hM K)
      have hB : MeasurableSet B := by
        rw [show B = (⋃ m : ℤ, {x : X | MarksAbove M K x m}) by ext x; simp [B]]
        exact MeasurableSet.iUnion (measurableSet_marksAbove hM K)
      have hU_inv (x y : S) (he : E x.val y.val) : x.val ∈ U ↔ y.val ∈ U := by
        obtain ⟨a, b, he⟩ := he
        change (∀ m, MarksAbove M K x.val m) ↔ (∀ m, MarksAbove M K y.val m)
        constructor
        · intro hx m
          have h := (marksAbove_congr hAgree K x y a b he
            (m + (siteNormal K a - siteNormal K b))).mp (hx _)
          simpa only [add_sub_cancel_right] using h
        · intro hy m
          exact (marksAbove_congr hAgree K x y a b he m).mpr (hy _)
      have hB_inv (x y : S) (he : E x.val y.val) : x.val ∈ B ↔ y.val ∈ B := by
        obtain ⟨a, b, he⟩ := he
        change (∃ m, MarksAbove M K x.val m) ↔ (∃ m, MarksAbove M K y.val m)
        constructor
        · rintro ⟨m, hx⟩
          exact ⟨_, (marksAbove_congr hAgree K x y a b he m).mp hx⟩
        · rintro ⟨m, hy⟩
          refine ⟨m + (siteNormal K a - siteNormal K b), (marksAbove_congr hAgree K x y a b he _).mpr ?_⟩
          simpa only [add_sub_cancel_right] using hy
      apply borelReducible_invariant_split E S U hU d hU_inv
      · exact positiveNormal_unbounded_reduces hT (S ∩ U) M hM
          (lateMark_mono Set.inter_subset_left hAgree) L i j hi hj
          (fun x => hPos ⟨x.val, x.property.1⟩) (fun x => x.property.2)
      let R := S ∩ Uᶜ
      have subR : R ⊆ S := Set.inter_subset_left
      apply borelReducible_invariant_split E R B hB d
        (fun x y => hB_inv ⟨x.val, subR x.property⟩ ⟨y.val, subR y.property⟩)
      · have hfin : ∀ x : ↥(R ∩ B), ∃ m, FiniteMarksLevel M K x.val m :=
          fun x => finiteMarksLevel_exists x.property.2 x.property.1.2
        simpa only [Nat.add_sub_cancel] using
          finiteMarkedLevel_reduces hd hT (R ∩ B) M hM
            (lateMark_mono (Set.inter_subset_left.trans subR) hAgree) K hK hfin
      let T := R ∩ Bᶜ
      let N := -K
      let marks (x : X) (v : Quadrant (d + 1)) := M x v ∧ 0 < siteNormal N v
      have hN : TwoSidedNormal N :=
        ⟨⟨k, neg_pos.mpr hKk⟩, ⟨j, neg_neg_of_pos hKj⟩⟩
      have hSub : positiveNormalSupport N ⊂ positiveNormalSupport L := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro t ht
          simp only [mem_positiveNormalSupport] at ht ⊢
          change 0 < -(K t) at ht
          by_cases htj : t = j
          · subst t
            omega
          · simp only [K, lowerNormal, if_neg htj] at ht
            split at ht <;> omega
        · intro eq
          have hi' : i ∈ positiveNormalSupport L := mem_positiveNormalSupport.mpr hi
          rw [← eq, mem_positiveNormalSupport] at hi'
          change 0 < -(K i) at hi'
          simp [K, lowerNormal, hij] at hi'
      have eventually (x : T) : ∃ n, ∀ v : Quadrant (d + 1), (∀ i, n ≤ v i) →
          M x.val v → 0 < siteNormal N v := by
        have hn : ¬ MarksAbove M K x.val 0 := fun h => x.property.2 ⟨0, h⟩
        obtain ⟨n, h⟩ := (not_isCofinal_iff _).mp hn
        refine ⟨n, fun v hv hm => ?_⟩
        rw [show N = -K from rfl, siteNormal_neg]
        have h' : ¬ 0 ≤ siteNormal K v := fun h' => h v hv ⟨hm, h'⟩
        omega
      have hTS : T ⊆ S := Set.inter_subset_left.trans subR
      have hLt : (positiveNormalSupport N).card < r := hr ▸ Finset.card_lt_card hSub
      exact ih _ hLt T marks
        (fun v => (hM v).inter (MeasurableSet.const _))
        (lateMark_eventual_filter (lateMark_mono hTS hAgree) eventually)
        N hN (fun x => cofinal_eventual_filter (hCof ⟨x.val, hTS x.property⟩) (eventually x))
        (fun _ _ hm => hm.2) rfl

theorem cofinal_avoids_finite_levels {d : ℕ} {M : Quadrant d → Prop}
    {L : Fin d → ℤ} (hNo : ∀ m : ℤ, ¬ IsCofinal (fun v => M v ∧ siteNormal L v = m))
    (I : Finset ℤ) :
    ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → (M u → siteNormal L u ∉ I) := by
  classical
  choose cutoff hcutoff using fun m => (not_isCofinal_iff _).mp (hNo m)
  refine ⟨I.sup cutoff, fun u hu hm hmem => ?_⟩
  exact hcutoff _ u (fun i => (Finset.le_sup hmem).trans (hu i)) ⟨hm, rfl⟩

/-- When no level is cofinal, the sign of a mark eventually agrees under matching shifts. -/
theorem lateMark_signFilter {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (S : Set X) (M : X → Quadrant d → Prop) (L : Fin d → ℤ)
    (hAgree : LateMarkCorrespondence S M)
    (hNo : ∀ (x : S) (m : ℤ), ¬ IsCofinal (fun v => M x.val v ∧ siteNormal L v = m)) :
    LateMarkCorrespondence S (fun x u => M x u ∧ 0 < siteNormal L u) := by
  intro x y a b he
  obtain ⟨n, hn⟩ := hAgree x y a b he
  let δ := siteNormal L a - siteNormal L b
  let I : Finset ℤ := Finset.Icc (min 0 δ) (max 0 δ)
  obtain ⟨m, hm⟩ := cofinal_avoids_finite_levels (hNo x) I
  refine ⟨max n m, fun u hu => ?_⟩
  have hagree := hn u (fun i => (le_max_left n m).trans (hu i))
  have hdepth : ∀ i, m ≤ (a + u) i := fun i => by
    have := (le_max_right n m).trans (hu i)
    change m ≤ a i + u i
    omega
  have hsign (hA : M x.val (a + u)) : 0 < siteNormal L (a + u) ↔ 0 < siteNormal L (b + u) := by
    have hnot := hm _ hdepth hA
    change siteNormal L (a + u) ∉ Finset.Icc (min 0 δ) (max 0 δ) at hnot
    simp only [Finset.mem_Icc, not_and] at hnot
    have hz : siteNormal L (a + u) - siteNormal L (b + u) = δ := by
      simp only [siteNormal_add, δ]
      omega
    constructor <;> intro hp <;> by_contra! hnp
    · exact hnot (by omega) (by omega)
    · exact hnot (by omega) (by omega)
  exact ⟨fun h => ⟨hagree.mp h.1, (hsign h.1).mp h.2⟩,
    fun h => ⟨hagree.mpr h.1, (hsign (hagree.mpr h.1)).mpr h.2⟩⟩

theorem missingPlaneReduction_proof
    (D : ℕ) (hD : 2 ≤ D) (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Quadrant D) X] (hT : ∀ a : Quadrant D, Measurable (fun x : X => a +ᵥ x))
    (_hfree : ∀ x : X, Function.Injective (fun a : Quadrant D => a +ᵥ x))
    (M : X → Set (Quadrant D)) (hBorel : ∀ u, MeasurableSet {x | u ∈ M x})
    (hCov : ∀ (a : Quadrant D) x, M (a +ᵥ x) = {u | a + u ∈ M x})
    (L : Fin D → ℤ) (hL : TwoSidedNormal L) :
    BorelReducible
      (fun x y : {x : X // IsCofinal (M x) ∧
        ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}} =>
        ActionRel (d := D) x.val y.val)
      (ShiftRel (D - 1) Cantor) := by
  classical
  cases D with
  | zero => omega
  | succ d =>
    let S : Set X := {x | IsCofinal (M x) ∧
      ∀ m : ℤ, ¬ IsCofinal (fun v => M x v ∧ siteNormal L v = m)}
    let pos (x : X) (u : Quadrant (d + 1)) := M x u ∧ 0 < siteNormal L u
    let neg (x : X) (u : Quadrant (d + 1)) := M x u ∧ 0 < siteNormal (-L) u
    let T : Set X := {x | IsCofinal (pos x)}
    let E := ActionRel (d := d + 1) (X := X)
    change BorelReducible (fun x y : S => E x.val y.val) (ShiftRel d Cantor)
    have hAgree : LateMarkCorrespondence S M := by
      intro x y a b he
      refine ⟨0, fun u _ => ?_⟩
      have h := congrArg M he
      rw [hCov a x.val, hCov b y.val] at h
      exact Iff.of_eq (congrFun h u)
    have posMeas (u : Quadrant (d + 1)) : MeasurableSet {x : X | pos x u} :=
      (hBorel u).inter (MeasurableSet.const _)
    have negMeas (u : Quadrant (d + 1)) : MeasurableSet {x : X | neg x u} :=
      (hBorel u).inter (MeasurableSet.const _)
    have posAgree : LateMarkCorrespondence S pos :=
      lateMark_signFilter S M L hAgree (fun x => x.property.2)
    have negAgree : LateMarkCorrespondence S neg := by
      apply lateMark_signFilter S M (-L) hAgree
      intro x m
      exact fun h => x.property.2 (-m) (isCofinal_mono h fun u hu => by
        refine ⟨hu.1, ?_⟩
        have hp := hu.2
        rw [siteNormal_neg] at hp
        omega)
    have hInv (x y : S) (he : E x.val y.val) : x.val ∈ T ↔ y.val ∈ T := by
      obtain ⟨a, b, he⟩ := he
      obtain ⟨n, hn⟩ := posAgree x y a b he
      exact isCofinal_late_congr a b n hn
    apply borelReducible_invariant_split E S T (measurableSet_isCofinal posMeas) d hInv
    · exact positiveNormal_reduces hD hT (S ∩ T) pos posMeas
        (lateMark_mono Set.inter_subset_left posAgree) L hL
        (fun x => x.property.2) (fun _ _ h => h.2)
    · have hNeg : TwoSidedNormal (-L) := by
        obtain ⟨i, hi⟩ := hL.1
        obtain ⟨j, hj⟩ := hL.2
        exact ⟨⟨j, neg_pos.mpr hj⟩, ⟨i, neg_neg_of_pos hi⟩⟩
      apply positiveNormal_reduces hD hT (S ∩ Tᶜ) neg negMeas
        (lateMark_mono Set.inter_subset_left negAgree) (-L) hNeg _ (fun _ _ h => h.2)
      intro x
      obtain ⟨n, hn⟩ := (not_isCofinal_iff (pos x.val)).mp x.property.2
      obtain ⟨m, hm⟩ := (not_isCofinal_iff _).mp (x.property.1.2 0)
      apply cofinal_eventual_filter (x.property.1.1 : IsCofinal (M x.val))
      refine ⟨max n m, fun u hu hmem => ?_⟩
      have ha : ¬ 0 < siteNormal L u := fun h => hn u
        (fun i => (le_max_left n m).trans (hu i)) ⟨hmem, h⟩
      have hb : ¬ siteNormal L u = 0 := fun h => hm u
        (fun i => (le_max_right n m).trans (hu i)) ⟨hmem, h⟩
      rw [siteNormal_neg]
      omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMissing

-- BEGIN COMPLETE MODULE Solutions.ComparisonMissingPlane
section
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem missingPlaneReduction
    (D : ℕ) (hD : 2 ≤ D) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Quadrant D) X] (hT : ∀ a : Quadrant D, Measurable (fun x : X => a +ᵥ x))
    (hfree : ∀ x : X, Function.Injective (fun a : Quadrant D => a +ᵥ x))
    (M : X → Set (Quadrant D)) (hBorel : ∀ u, MeasurableSet {x | u ∈ M x})
    (hCov : ∀ (a : Quadrant D) x, M (a +ᵥ x) = {u | a + u ∈ M x})
    (L : Fin D → ℤ) (hL : TwoSidedNormal L) :
    BorelReducible
      (fun x y : {x : X // IsCofinal (M x) ∧
        ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}} =>
        ActionRel (d := D) x.val y.val)
      (ShiftRel (D - 1) Cantor) :=
  missingPlaneReduction_proof D hD X hT hfree M hBorel hCov L hL

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonMissingPlane

-- BEGIN COMPLETE MODULE ComparisonProof.ResidualSplit
section
                                      
                                       

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem failedLevel_reduce {D : ℕ} (hD : 2 ≤ D) (L h : Fin D → ℤ)
    (hL : TwoSidedNormal L) (hn : h ≠ 0) :
    BorelReducible (FailedLevelRel L h) (ShiftRel (D - 1) Cantor) := by
  let X := FreeArray D Bool
  letI : StandardBorelSpace X := (measurableSet_hasFreeTranslates (A := Bool)).standardBorel
  letI : AddAction (Quadrant D) X := periodFreeArrayAction D Bool
  let M (x : X) : Set (Quadrant D) := {u | Disagrees x.val h u}
  have hM (u : Quadrant D) : MeasurableSet {x : X | u ∈ M x} :=
    (measurableSet_disagrees h u).preimage measurable_subtype_coe
  have cov (a : Quadrant D) (x : X) : M (a +ᵥ x) = {u | a + u ∈ M x} := by
    ext u
    exact disagrees_forward_iff x.val h u a
  let Y := {x : X // IsCofinal (M x) ∧
    ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}}
  let f (x : FailedLevelArray L h) : Y := ⟨⟨x.val, x.property.1⟩,
    isCofinal_disagrees_of_free x.property.1 hn,
    fun m hm => x.property.2 ⟨m, fun n => by
      obtain ⟨u, hu, hdis, hlevel⟩ := hm n
      exact ⟨u, hu, hlevel, hdis⟩⟩⟩
  have hf : BorelReducible (FailedLevelRel L h) (fun x y : Y => ActionRel (d := D) x.val y.val) := by
    refine ⟨f, measurable_subtype_coe.subtype_mk.subtype_mk, ?_⟩
    intro x y
    constructor
    · rintro ⟨a, b, eq⟩
      exact ⟨a, b, Subtype.ext eq⟩
    · rintro ⟨a, b, eq⟩
      exact ⟨a, b, congrArg Subtype.val eq⟩
  exact hf.trans (missingPlaneReduction D hD X periodFreeArrayAction_measurable
    periodFreeArrayAction_free M hM cov L hL)

theorem residualDisjointSum_proof (d : ℕ) (hd : 2 ≤ d) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) :=
  residualDisjointSum_of_levelReduction d hd (failedLevel_reduce (by omega))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.ResidualSplit

-- BEGIN COMPLETE MODULE ComparisonProof.FiniteClock
section
                                 
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev FiniteFreeCantor (d : ℕ) :=
  {x : Quadrant d → Cantor // (tailOrbitLimit x).Finite ∧ HasFreeTranslates x}

theorem hasFreeTranslates_forward {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) (a : Quadrant d) : HasFreeTranslates (forward a x) := by
  intro b c h
  change forward b (forward a x) = forward c (forward a x) at h
  rw [forward_add_eq, forward_add_eq] at h
  exact add_right_cancel (hx h)

def finiteFreeForward {d : ℕ} (a : Quadrant d) (x : FiniteFreeCantor d) :
    FiniteFreeCantor d :=
  ⟨forward a x.val, (tailOrbitLimit_forward_eq x.val a).symm ▸ x.property.1,
    hasFreeTranslates_forward x.property.2 a⟩

theorem finiteFreeForward_measurable {d : ℕ} (a : Quadrant d) :
    Measurable (finiteFreeForward a) :=
  ((forward_measurable a).comp measurable_subtype_coe).subtype_mk

noncomputable def finiteOrbitPeriod {d : ℕ} (x : FiniteFreeCantor d) : ℕ :=
  (tailOrbitLimit x.val).ncard.factorial

@[simp] theorem finiteOrbitPeriod_forward {d : ℕ} (a : Quadrant d) (x : FiniteFreeCantor d) :
    finiteOrbitPeriod (finiteFreeForward a x) = finiteOrbitPeriod x := by
  exact congrArg (fun K : Set (Quadrant d → Cantor) => K.ncard.factorial)
    (tailOrbitLimit_forward_eq x.val a)

def finiteOrbitDisagrees {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) (j : ℕ) : Prop :=
  ∃ u : Quadrant d, x.val u j ≠ x.val (u + axisSite i (finiteOrbitPeriod x)) j

theorem finiteOrbitDisagrees_exists {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) :
    ∃ j, finiteOrbitDisagrees i x j := by
  by_contra! h
  let v := axisSite i (finiteOrbitPeriod x)
  have equal : forward v x.val = forward 0 x.val := by
    funext u j
    have e : x.val u j = x.val (u + axisSite i (finiteOrbitPeriod x)) j :=
      not_ne_iff.mp (fun ne => h j ⟨u, ne⟩)
    simpa [forward, v] using e.symm
  exact axisSite_ne_zero i (Nat.factorial_ne_zero _) (x.property.2 equal)

/-- The first layer on which the factorial period of the tail limit still
has a disagreement. Its value tends to infinity along deep crops. -/
noncomputable def finiteTailClock {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) : ℕ := by
  classical
  exact Nat.find (finiteOrbitDisagrees_exists i x)

theorem finiteTailClock_spec {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d) :
    finiteOrbitDisagrees i x (finiteTailClock i x) := by
  classical
  exact Nat.find_spec (finiteOrbitDisagrees_exists i x)

theorem finiteTailClock_measurable {d : ℕ} (i : Fin d) :
    Measurable (finiteTailClock i) := by
  classical
  have hp : Measurable (finiteOrbitPeriod (d := d)) :=
    (measurable_of_countable Nat.factorial).comp
      ((measurable_cantorTailOrbit_ncard d).comp measurable_subtype_coe)
  refine measurable_find (finiteOrbitDisagrees_exists i) fun j => ?_
  refine measurableSet_countable_choice_test
    (P := fun m x => ∃ u : Quadrant d, x.val u j ≠ x.val (u + axisSite i m) j) hp fun m => ?_
  have e : {x : FiniteFreeCantor d | ∃ u, x.val u j ≠ x.val (u + axisSite i m) j} =
      ⋃ u : Quadrant d, {x : FiniteFreeCantor d | x.val u j ≠ x.val (u + axisSite i m) j} := by
    ext x
    simp
  rw [e]
  refine MeasurableSet.iUnion fun u =>
    (measurableSet_eq_fun ?_ ?_).compl
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply u).comp measurable_subtype_coe)
  · exact (measurable_pi_apply j).comp
      ((measurable_pi_apply (u + axisSite i m)).comp measurable_subtype_coe)

theorem finiteTailClock_uniform_growth {d : ℕ} (i : Fin d) (x : FiniteFreeCantor d)
    (bound : ℕ) :
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ j, n ≤ u j) →
      bound ≤ finiteTailClock i (finiteFreeForward u x) := by
  classical
  choose n hn using finiteTail_bit_eventually_agrees x.val x.property.1 i
  let N := (Finset.range bound).sup n
  refine ⟨N, ?_⟩
  intro u hu
  by_contra! h
  let k := finiteTailClock i (finiteFreeForward u x)
  have hk : n k ≤ N := Finset.le_sup (f := n) (Finset.mem_range.mpr h)
  obtain ⟨w, hw⟩ := finiteTailClock_spec i (finiteFreeForward u x)
  have eq := hn k (w + u) (fun j => hk.trans ((hu j).trans (Nat.le_add_left (u j) (w j))))
  apply hw
  change x.val (w + u) k =
    x.val (w + axisSite i (finiteOrbitPeriod (finiteFreeForward u x)) + u) k
  rw [finiteOrbitPeriod_forward, add_right_comm w]
  exact eq

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FiniteClock

-- BEGIN COMPLETE MODULE ComparisonProof.FiniteProduct
section
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def FiniteFreeCantorRel (d : ℕ) (x y : FiniteFreeCantor d) : Prop :=
  CommonFuture x.val y.val

/-- The finite-limit clock stores the parameter sequence beyond a
common index that tends uniformly to infinity in deep orthants. -/
theorem finiteFreeProduct_to_cantor {d : ℕ} (axis : Fin d) :
    BorelReducible (ProdRel (FiniteFreeCantorRel d) E1) (ShiftRel d Cantor) := by
  obtain ⟨code, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      ((Quadrant d → Cantor) × ℕ × (ℕ → Cantor))
  let X := FiniteFreeCantor d × (ℕ → Cantor)
  let clock (p : X) (u : Quadrant d) :=
    finiteTailClock axis (finiteFreeForward u p.1)
  let tuple (p : X) (u : Quadrant d) :=
    (forward u p.1.val, clock p u, fun j => p.2 (clock p u + j))
  let name (p : X) (u : Quadrant d) := code (tuple p u)
  have hmeas : Measurable name := by
    apply measurable_pi_lambda
    intro u
    have hclock : Measurable fun p : X => clock p u :=
      (finiteTailClock_measurable axis).comp ((finiteFreeForward_measurable u).comp measurable_fst)
    have hcrop : Measurable fun p : X => forward u p.1.val :=
      (forward_measurable u).comp (measurable_subtype_coe.comp measurable_fst)
    have hseq : Measurable fun p : X => fun j => p.2 (clock p u + j) := by
      apply measurable_pi_lambda
      intro j
      exact measurable_countable_eval measurable_snd
        ((measurable_of_countable (fun n : ℕ => n + j)).comp hclock)
    exact hc.comp (hcrop.prodMk (hclock.prodMk hseq))
  refine ⟨name, hmeas, ?_⟩
  intro x y
  constructor
  · rintro ⟨⟨a, b, hab⟩, ⟨k, hk⟩⟩
    obtain ⟨m, hm⟩ := finiteTailClock_uniform_growth axis x.1 k
    let pad : Quadrant d := fun _ => m
    have he := commonFuture_pad hab pad
    refine ⟨a + pad, b + pad, ?_⟩
    funext w
    let u := w + (a + pad)
    let v := w + (b + pad)
    have states : forward u x.1.val = forward v y.1.val := by
      simpa only [u, v, forward_add_eq] using congrArg (forward w) he
    have sameClock : clock x u = clock y v :=
      congrArg (finiteTailClock axis) (Subtype.ext states)
    have deep : ∀ j, m ≤ u j := by
      intro j
      change m ≤ w j + (a j + m)
      omega
    have bound : k ≤ clock x u := hm u deep
    have sameTail : (fun j => x.2 (clock x u + j)) = fun j => y.2 (clock y v + j) := by
      funext j
      rw [← sameClock]
      exact hk _ (bound.trans (Nat.le_add_right _ _))
    change code (tuple x u) = code (tuple y v)
    exact congrArg code (Prod.ext states (Prod.ext sameClock sameTail))
  · rintro ⟨a, b, hab⟩
    have he := congrFun hab 0
    have htuple : tuple x a = tuple y b := hinj (by simpa [forward, name] using he)
    have hstates := congrArg Prod.fst htuple
    have hclock := congrArg (fun p => p.2.1) htuple
    have hsuffix := congrArg (fun p => p.2.2) htuple
    refine ⟨⟨a, b, hstates⟩, clock x a, ?_⟩
    intro t ht
    have eq := congrFun hsuffix (t - clock x a)
    change x.2 (clock x a + (t - clock x a)) =
      y.2 (clock y b + (t - clock x a)) at eq
    change clock x a = clock y b at hclock
    rwa [← hclock, Nat.add_sub_of_le ht] at eq

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FiniteProduct

-- BEGIN COMPLETE MODULE Solutions.ComparisonCantorProduct
section
                                    
                                      
                                      
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem cantorProductToBinary (d : ℕ) (hd : 1 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) := by
  let X := FreeArray d Cantor × (ℕ → Cantor)
  let E := ProdRel (FreeShiftRel d Cantor) E1
  let P : Set X := {p | (tailOrbitLimit p.1.val).Infinite}
  have hP : MeasurableSet P := by
    have hi := measurableSet_tailOrbitInfinite (cantorArrayProbe (d := d))
      cantorArrayProbe_continuous cantorArrayProbe_separates isClopen_univ
    simpa only [Set.inter_univ] using
      hi.preimage (measurable_subtype_coe.comp (measurable_fst : Measurable (Prod.fst : X → _)))
  have invariant (x y : X) (h : E x y) : x ∈ P ↔ y ∈ P := by
    change (tailOrbitLimit x.1.val).Infinite ↔ (tailOrbitLimit y.1.val).Infinite
    rw [tailOrbitLimit_commonFuture_eq h.1]
  have inf : BorelReducible (fun x y : P => E x.val y.val) (ShiftRel (d + 1) Bool) := by
    let g (x : P) : InfiniteTailOrbitArray d Cantor × (ℕ → Cantor) :=
      (⟨x.val.1.val, x.property⟩, x.val.2)
    have hg : Measurable g :=
      (((measurable_subtype_coe.comp measurable_fst).comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have reduction : BorelReducible (fun x y : P => E x.val y.val)
        (ProdRel (InfiniteCantorRel d) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
    exact reduction.trans (infiniteCantorProduct_to_binary d)
  have fin : BorelReducible (fun x y : (Pᶜ : Set X) => E x.val y.val)
      (ShiftRel (d + 1) Bool) := by
    classical
    let g (x : (Pᶜ : Set X)) : FiniteFreeCantor d × (ℕ → Cantor) :=
      (⟨x.val.1.val, Classical.not_not.mp x.property, x.val.1.property⟩, x.val.2)
    have hg : Measurable g :=
      (((measurable_subtype_coe.comp measurable_fst).comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have reduction : BorelReducible (fun x y : (Pᶜ : Set X) => E x.val y.val)
        (ProdRel (FiniteFreeCantorRel d) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
    exact reduction.trans ((finiteFreeProduct_to_cantor ⟨0, by omega⟩).trans
      (cantorShift_to_successorBinary d))
  exact (borelReducible_product_left E1 ((freeReplacement Cantor).1 d hd)).trans
    ((borelReducible_complement_split E P hP invariant).trans
      ((borelReducible_sum_map inf fin).trans (binaryShift_absorbs_sum (Fin.last d))))

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE Solutions.ComparisonCantorProduct

-- BEGIN COMPLETE MODULE Solutions.ComparisonBinaryProduct
section
                                      
                                    
                                        

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem binaryProductToResidual (d : ℕ) (hd : 2 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (StrongResidualRel (d + 1)) ∧
    BorelReducible (StrongResidualRel (d + 1)) (ResidualRel (d + 1)) := by
  cases d with
  | zero => omega
  | succ r =>
    let P := defectiveArrays (d := r + 1) (fun _ _ => True)
    have measP : MeasurableSet P := measurableSet_defectiveArrays _
    have inv (x y : Quadrant (r + 1) → Bool) (h : ShiftRel (r + 1) Bool x y) : x ∈ P ↔ y ∈ P :=
      exists_congr (markDefect_commonFuture _ h)
    have good (x : (Pᶜ : Set _)) : HasStrongResidualDisagreements x.val := by
      by_contra hn
      exact x.property ((strong_defective_iff hd x.val).mpr hn)
    have bad : BorelReducible (fun x y : P => CommonFuture x.val y.val) (ShiftRel r Cantor) :=
      defectiveArrays_reduce hd _ (failedLevel_reduce hd)
    let fGood (x : (Pᶜ : Set _)) : StrongResidualArray (r + 1) := ⟨x.val, good x⟩
    have fGoodMeas : Measurable fGood := measurable_subtype_coe.subtype_mk
    have goodReducible : BorelReducible (fun x y : (Pᶜ : Set _) => CommonFuture x.val y.val)
        (StrongResidualRel (r + 1)) := ⟨fGood, fGoodMeas, fun _ _ => Iff.rfl⟩
    have canSplit := borelReducible_complement_split (ShiftRel (r + 1) Bool) P measP inv
    have absorb := strongResidual_absorbs_sum (Fin.last (r + 1))
    have base : BorelReducible (ShiftRel (r + 1) Bool) (StrongResidualRel (r + 2)) :=
      canSplit.trans ((borelReducible_sum_map (bad.trans (residualPolygonEmbedding r (by omega)).2)
        (goodReducible.trans (strongBinary_to_successorStrong hd))).trans absorb)
    let EP := ProdRel (ShiftRel (r + 1) Bool) E1
    let Q : Set ((Quadrant (r + 1) → Bool) × (ℕ → Cantor)) := {p | p.1 ∈ P}
    have measQ : MeasurableSet Q := measP.preimage measurable_fst
    have split := borelReducible_complement_split EP Q measQ
      (fun x y h => inv x.1 y.1 h.1)
    have left : BorelReducible (fun x y : Q => EP x.val y.val) (StrongResidualRel (r + 2)) := by
      let g (x : Q) : P × (ℕ → Cantor) := (⟨x.val.1, x.property⟩, x.val.2)
      have hg : Measurable g := ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe)
      have first : BorelReducible (fun x y : Q => EP x.val y.val)
          (ProdRel (fun x y : P => CommonFuture x.val y.val) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
      exact first.trans ((borelReducible_product_left E1 bad).trans ((cantorProductToBinary r (by omega)).trans base))
    have right : BorelReducible (fun x y : (Qᶜ : Set _) => EP x.val y.val) (StrongResidualRel (r + 2)) := by
      let p (x : (Qᶜ : Set _)) : (Pᶜ : Set _) := ⟨x.val.1, x.property⟩
      let g (x : (Qᶜ : Set _)) : StrongResidualArray (r + 1) × (ℕ → Cantor) := (fGood (p x), x.val.2)
      have hp : Measurable p := (measurable_fst.comp measurable_subtype_coe).subtype_mk
      have hg : Measurable g := (fGoodMeas.comp hp).prodMk (measurable_snd.comp measurable_subtype_coe)
      have first : BorelReducible (fun x y : (Qᶜ : Set _) => EP x.val y.val)
          (ProdRel (StrongResidualRel (r + 1)) E1) := ⟨g, hg, fun _ _ => Iff.rfl⟩
      exact first.trans (strongBinaryProduct_to_successorStrong hd)
    exact ⟨split.trans ((borelReducible_sum_map left right).trans absorb), strongResidual_to_residual (by omega)⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonBinaryProduct

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

open HypersmoothCounterexamples in
theorem solution
    (d : ℕ) (hd : 2 ≤ d) :
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (StrongResidualRel (d + 1)) ∧
    BorelReducible (StrongResidualRel (d + 1)) (ResidualRel (d + 1)) := by
  first
  | exact @HypersmoothCounterexamples.Comparisons.binaryProductToResidual
  | apply @HypersmoothCounterexamples.Comparisons.binaryProductToResidual <;> assumption

#print axioms solution
