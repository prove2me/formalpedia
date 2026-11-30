-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.residualPolygonEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T16:39:01.734888+00:00
-- url     : https://prove2.me/submissions/849cba03-42d8-4a39-a6a5-2e82f014d9fc

import Definitions.hex_10.hex_77.Def_Hypersmooth20261125
import Definitions.hex_ab.hex_0d.Def_QuadrantComparisons20261127
import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Encodable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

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

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

open HypersmoothCounterexamples in
theorem solution
    (r : ℕ) (hr : 1 ≤ r) :
    (∃ f : FreeArray r Cantor → StrongResidualArray (r + 2),
      Continuous f ∧ Function.Injective f ∧
        ∀ x y, FreeShiftRel r Cantor x y ↔ StrongResidualRel (r + 2) (f x) (f y)) ∧
    BorelReducible (ShiftRel r Cantor) (StrongResidualRel (r + 2)) := by
  first
  | exact @HypersmoothCounterexamples.Comparisons.residualPolygonEmbedding
  | apply @HypersmoothCounterexamples.Comparisons.residualPolygonEmbedding <;> assumption

#print axioms solution
