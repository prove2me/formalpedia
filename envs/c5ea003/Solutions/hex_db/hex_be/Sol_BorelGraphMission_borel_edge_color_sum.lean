-- Prove2me | solution 1 for BorelGraphMission.borel_edge_color_sum
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T09:16:15.503341+00:00
-- url     : https://prove2.me/submissions/ded83134-65b1-4857-89c8-a6f3149b3c34

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Order.Disjointed
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.CantorScheme

/- From BorelGraphMission.CountableCover. -/

section
/-
Adapted by Codex for Mathlib c5ea003 from David Benbennick's public
Lusin–Novikov Lean solution on Prove2Me, under Apache-2.0.
https://prove2.me/theorems/56a36182-ad8e-45dd-8475-a3b0c721fc6a
Accepted submission f9fe662d-527c-4889-82f1-90b6df10dbbc.
The mathematical proof follows Forte Shinko's Lusin–Novikov via sigma-ideals.
Changes include targeted imports, omission of unused blueprint sections, and API ports.
-/


set_option autoImplicit false

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-!
# Route to Lusin–Novikov and Feldman–Moore (lemma list, all `sorry`)

Each lemma's docstring gives the proof idea, the Mathlib API (every name checked with `#check`
against Mathlib `0df444a3`), and a size estimate in lines of Lean. See `PLAN.md` for the
narrative.

* §A: **Shinko's Lusin–Novikov theorem**, metric form (F. Shinko, *Lusin–Novikov via σ-ideals*,
  2024; local copy `sources/shinko-lusin-novikov-via-sigma-ideals.pdf`). A continuous map from a
  complete separable metric space with countable fibres is covered by countably many Borel
  partial sections. The proof uses no analytic sets, only closed sets, Borel sets, and Cantor's
  intersection theorem.
* §B: glue to standard Borel spaces, giving (LN-1)…(LN-5) of `Statements.lean`.
* §C: Feldman–Moore, giving (FM) and (FM-group) of `Statements.lean`.
* §D: the CFW-facing consequences: the counting measure `m`, CFW Lemma 3(a), CFW Lemma 3(b), and
  the left-to-right mean swap. These are downstream, not part of LN/FM.
-/
/-! ## §A. Shinko's theorem (metric form) -/
/-- A Borel partial section of `f`: a Borel set on which `f` is injective. -/
def IsBorelSection (f : X → Y) (A : Set X) : Prop :=
  MeasurableSet A ∧ InjOn f A

/-- Shinko's σ-ideal `I`: sets covered by countably many Borel partial sections. -/
def InI (f : X → Y) (A : Set X) : Prop :=
  ∃ S : ℕ → Set X, (∀ n, IsBorelSection f (S n)) ∧ A ⊆ ⋃ n, S n

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-!
# §A of the Lusin–Novikov route: Shinko's theorem (metric form), proved

Proofs of every theorem in §A (`section Shinko`) of `Solutions.LN.Blueprint`, restated verbatim
in the namespace `CFWPlan.Route.PartA`. The definitions `IsBorelSection`, `InI` and `IsNullFam`
are the Blueprint's (`CFWPlan.Route.*`). The argument follows F. Shinko, *Lusin–Novikov via
σ-ideals* (2024).

Note on names: inside this namespace an unqualified `InI.mono` resolves to
`CFWPlan.Route.PartA.InI.mono` (innermost namespace first), but dot notation `h.mono` on
`h : InI f A` would resolve to the Blueprint's unproved stub `CFWPlan.Route.InI.mono`, so the proofs
below never use dot notation on `InI` / `IsNullFam` hypotheses.
-/
/-! ### A1. The σ-ideal `I` -/
/-- **A1a.** `I` is hereditary. -/
theorem InI.mono {f : X → Y} {A B : Set X} (hB : InI f B) (hAB : A ⊆ B) : InI f A := by
  obtain ⟨S, hS, hBS⟩ := hB
  exact ⟨S, hS, hAB.trans hBS⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A1b.** Borel partial sections are in `I`. -/
theorem inI_of_isBorelSection {f : X → Y} {A : Set X} (hA : IsBorelSection f A) : InI f A :=
  ⟨fun _ => A, fun _ => hA, subset_iUnion (fun _ : ℕ => A) 0⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- The empty set is a Borel partial section. -/
theorem isBorelSection_empty (f : X → Y) : IsBorelSection f ∅ :=
  ⟨MeasurableSet.empty, injOn_empty f⟩

/-- The empty set is in `I`. -/
theorem inI_empty (f : X → Y) : InI f ∅ :=
  inI_of_isBorelSection (isBorelSection_empty f)

/-- **A1c.** `I` is closed under countable unions. -/
theorem InI.iUnion {ι : Type*} [Countable ι] {f : X → Y} {A : ι → Set X}
    (hA : ∀ i, InI f (A i)) : InI f (⋃ i, A i) := by
  choose S hS hAS using hA
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine InI.mono (inI_empty f) ?_
    intro x hx
    obtain ⟨i, _⟩ := mem_iUnion.1 hx
    exact (IsEmpty.false i).elim
  · obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun m => S (e m).1 (e m).2, fun m => hS _ _, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAS i hi)
    obtain ⟨m, hm⟩ := he (i, n)
    exact mem_iUnion.2 ⟨m, by rw [hm]; exact hn⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Shinko's "null" finite family: a Borel cover `(B i)` of `Y`, indexed like the family,
with each `G i ∩ f⁻¹(B i)` in `I`. A singleton family `{A}` is null iff `A ∈ I`. -/
def IsNullFam {τ : Type*} (f : X → Y) (G : τ → Set X) : Prop :=
  ∃ B : τ → Set Y, (∀ i, MeasurableSet (B i)) ∧ (∀ y, ∃ i, y ∈ B i) ∧
    ∀ i, InI f (G i ∩ f ⁻¹' B i)

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- `I` is closed under binary unions. -/
theorem InI.union {f : X → Y} {A B : Set X} (hA : InI f A) (hB : InI f B) : InI f (A ∪ B) := by
  rw [union_eq_iUnion]
  exact InI.iUnion fun b => by cases b <;> assumption

/-! ### A2–A5. Null families -/
/-- **A2a.** A family with an empty member is null. -/
theorem isNullFam_of_eq_empty {τ : Type*} {f : X → Y} {G : τ → Set X} {i₀ : τ}
    (h : G i₀ = ∅) : IsNullFam f G := by
  classical
  refine ⟨fun i => if i = i₀ then univ else ∅, fun i => ?_, fun y => ⟨i₀, by simp⟩,
    fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  · by_cases hi : i = i₀
    · subst hi
      rw [h, empty_inter]
      exact inI_empty f
    · simp only [hi, if_false, preimage_empty, inter_empty]
      exact inI_empty f

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A2b.** A one-member family is null iff its member is in `I`. -/
theorem isNullFam_unique_iff {τ : Type*} [Unique τ] {f : X → Y} {G : τ → Set X} :
    IsNullFam f G ↔ InI f (G default) := by
  constructor
  · rintro ⟨B, -, hcov, hI⟩
    have hB : B default = univ := eq_univ_of_forall fun y => by
      obtain ⟨i, hi⟩ := hcov y
      rwa [Unique.eq_default i] at hi
    have h := hI default
    rwa [hB, preimage_univ, inter_univ] at h
  · intro h
    refine ⟨fun _ => univ, fun _ => MeasurableSet.univ, fun y => ⟨default, mem_univ y⟩,
      fun i => ?_⟩
    rw [Unique.eq_default i, preimage_univ, inter_univ]
    exact h

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A3.** If `G ∘ p` is null for some `p` from a countable type, then `G` is null. -/
theorem IsNullFam.of_comp {σ τ : Type*} [Countable σ] {f : X → Y}
    {G : τ → Set X} (p : σ → τ) (h : IsNullFam f (G ∘ p)) : IsNullFam f G := by
  obtain ⟨B, hBm, hcov, hI⟩ := h
  refine ⟨fun s => ⋃ (t : σ) (_ : p t = s), B t,
    fun s => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hBm t,
    fun y => ?_, fun s => ?_⟩
  · obtain ⟨t, ht⟩ := hcov y
    exact ⟨p t, mem_iUnion₂.2 ⟨t, rfl, ht⟩⟩
  · refine InI.mono (InI.iUnion hI) ?_
    rintro x ⟨hx, hx'⟩
    simp only [mem_preimage, mem_iUnion] at hx'
    obtain ⟨t, rfl, ht⟩ := hx'
    exact mem_iUnion.2 ⟨t, hx, ht⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A4. Shinko's Lemma 1** (duplicate-member form). -/
theorem IsNullFam.of_split {τ : Type*} [Countable τ] [DecidableEq τ] {f : X → Y}
    (hf : Measurable f) {G : τ → Set X} {j k : τ} (hjk : j ≠ k) (hGjk : G j = G k)
    (hU : MeasurableSet (G j)) {ι : Type*} [Countable ι] {V W : ι → Set X}
    (hV : ∀ n, MeasurableSet (V n)) (hW : ∀ n, MeasurableSet (W n))
    (hcov : ∀ x ∈ G j, ∀ x' ∈ G j, x ≠ x' → ∃ n, x ∈ V n ∧ x' ∈ W n)
    (h : ∀ n, IsNullFam f (update (update G j (V n)) k (W n))) : IsNullFam f G := by
  choose B hBm hBcov hBI using h
  have hj : ∀ n, update (update G j (V n)) k (W n) j = V n := fun n => by
    rw [update_of_ne hjk, update_self]
  have hk : ∀ n, update (update G j (V n)) k (W n) k = W n := fun n => update_self _ _ _
  have ho : ∀ n i, i ≠ j → i ≠ k → update (update G j (V n)) k (W n) i = G i :=
    fun n i hij hik => by rw [update_of_ne hik, update_of_ne hij]
  -- the part of `Y` claimed by the other members
  set O : Set Y := ⋃ (i : τ) (_ : i ≠ j ∧ i ≠ k), ⋃ n, B n i with hO
  have hOm : MeasurableSet O :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun n => hBm n i
  -- the removed part of `G j`
  set R : Set X := (⋃ n, V n ∩ f ⁻¹' B n j) ∪ ⋃ n, W n ∩ f ⁻¹' B n k with hR
  have hRm : MeasurableSet R :=
    (MeasurableSet.iUnion fun n => (hV n).inter (hf (hBm n j))).union
      (MeasurableSet.iUnion fun n => (hW n).inter (hf (hBm n k)))
  have hRI : InI f R := by
    refine InI.union (InI.iUnion fun n => ?_) (InI.iUnion fun n => ?_)
    · have := hBI n j
      rwa [hj] at this
    · have := hBI n k
      rwa [hk] at this
  have hZ : IsBorelSection f ((G j ∩ f ⁻¹' Oᶜ) \ R) := by
    refine ⟨(hU.inter (hf hOm.compl)).diff hRm, ?_⟩
    rintro x ⟨⟨hxU, hxO⟩, hxR⟩ x' ⟨⟨hx'U, -⟩, hx'R⟩ hxx'
    by_contra hne
    obtain ⟨n, hxV, hx'W⟩ := hcov x hxU x' hx'U hne
    obtain ⟨i, hi⟩ := hBcov n (f x)
    by_cases hij : i = j
    · subst hij
      exact hxR (Or.inl (mem_iUnion.2 ⟨n, hxV, hi⟩))
    by_cases hik : i = k
    · subst hik
      refine hx'R (Or.inr (mem_iUnion.2 ⟨n, hx'W, ?_⟩))
      show f x' ∈ B n i
      rw [← hxx']
      exact hi
    · exact hxO (mem_iUnion₂.2 ⟨i, ⟨hij, hik⟩, mem_iUnion.2 ⟨n, hi⟩⟩)
  refine ⟨fun i => if i = j then Oᶜ else if i = k then ∅ else ⋃ n, B n i, fun i => ?_,
    fun y => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact hOm.compl
    · exact MeasurableSet.empty
    · exact MeasurableSet.iUnion fun n => hBm n i
  · by_cases hy : y ∈ O
    · obtain ⟨i, ⟨hij, hik⟩, hyi⟩ := mem_iUnion₂.1 hy
      exact ⟨i, by simp only [hij, hik, if_false]; exact hyi⟩
    · exact ⟨j, by simp only [if_true]; exact hy⟩
  · by_cases hij : i = j
    · subst hij
      simp only [if_true]
      refine InI.mono (InI.union (inI_of_isBorelSection hZ) hRI) ?_
      intro x hx
      by_cases hxR : x ∈ R
      · exact Or.inr hxR
      · exact Or.inl ⟨hx, hxR⟩
    by_cases hik : i = k
    · subst hik
      simp only [hij, if_false, if_true, preimage_empty, inter_empty]
      exact inI_empty f
    · simp only [hij, hik, if_false]
      refine InI.mono (InI.iUnion fun n => hBI n i) ?_
      rintro x ⟨hx, hx'⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
      refine mem_iUnion.2 ⟨n, ?_, hn⟩
      rw [ho n i hij hik]
      exact hx

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A5. Shinko's Lemma 2.** Refine by a countable Borel cover `(A m)` of `Y`. -/
theorem IsNullFam.of_cover {τ : Type*} {f : X → Y} {G : τ → Set X} {ι : Type*} [Countable ι]
    {A : ι → Set Y} (hA : ∀ m, MeasurableSet (A m)) (hAcov : ⋃ m, A m = univ)
    (h : ∀ m, IsNullFam f fun i => G i ∩ f ⁻¹' A m) : IsNullFam f G := by
  choose B hBm hBcov hBI using h
  refine ⟨fun i => ⋃ m, A m ∩ B m i,
    fun i => MeasurableSet.iUnion fun m => (hA m).inter (hBm m i), fun y => ?_, fun i => ?_⟩
  · have hy : y ∈ ⋃ m, A m := hAcov.symm ▸ mem_univ y
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    obtain ⟨i, hi⟩ := hBcov m y
    exact ⟨i, mem_iUnion.2 ⟨m, hm, hi⟩⟩
  · refine InI.mono (InI.iUnion fun m => hBI m i) ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨m, hm, hm'⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨m, ⟨hx, hm⟩, hm'⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A6–A7. Shinko's two observations -/
/-- **A6. Observation 1.** The off-diagonal of a closed `U` is covered by countably many
products `V n × W n` of disjoint closed subsets of `U` of diameter `≤ ε`. -/
theorem exists_split_cover [SeparableSpace X] {U : Set X} (hU : IsClosed U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V W : ℕ → Set X, (∀ n, IsClosed (V n)) ∧ (∀ n, IsClosed (W n)) ∧ (∀ n, V n ⊆ U) ∧
      (∀ n, W n ⊆ U) ∧ (∀ n, Disjoint (V n) (W n)) ∧
      (∀ n, Bornology.IsBounded (V n) ∧ diam (V n) ≤ ε) ∧
      (∀ n, Bornology.IsBounded (W n) ∧ diam (W n) ≤ ε) ∧
      ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' → ∃ n, x ∈ V n ∧ x' ∈ W n := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ => ∅, fun _ => ∅, fun _ => isClosed_empty, fun _ => isClosed_empty,
      fun _ => empty_subset _, fun _ => empty_subset _, fun _ => disjoint_empty _,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩, fun x => ?_⟩
    exact (IsEmpty.false x).elim
  obtain ⟨d, hd⟩ := exists_dense_seq X
  -- radii
  set ρ : ℕ → ℝ := fun r => ε / (2 * ((r : ℝ) + 1)) with hρ
  have hρpos : ∀ r, 0 < ρ r := fun r => by positivity
  have hρle : ∀ r, 2 * ρ r ≤ ε := fun r => by
    have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [r.cast_nonneg (α := ℝ)]
    simp only [hρ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- the cover indexed by `ℕ × ℕ × ℕ`
  let V' : ℕ × ℕ × ℕ → Set X := fun i =>
    if 2 * ρ i.2.2 < dist (d i.1) (d i.2.1) then U ∩ closedBall (d i.1) (ρ i.2.2) else ∅
  let W' : ℕ × ℕ × ℕ → Set X := fun i =>
    if 2 * ρ i.2.2 < dist (d i.1) (d i.2.1) then U ∩ closedBall (d i.2.1) (ρ i.2.2) else ∅
  have hsmall : ∀ (c : X) (r : ℕ), Bornology.IsBounded (U ∩ closedBall c (ρ r)) ∧
      diam (U ∩ closedBall c (ρ r)) ≤ ε := fun c r =>
    ⟨isBounded_closedBall.subset inter_subset_right,
      ((diam_mono inter_subset_right isBounded_closedBall).trans
        (diam_closedBall (hρpos r).le)).trans (hρle r)⟩
  have hemp : Bornology.IsBounded (∅ : Set X) ∧ diam (∅ : Set X) ≤ ε :=
    ⟨Bornology.isBounded_empty, by simp [hε.le]⟩
  let e := Denumerable.eqv (ℕ × ℕ × ℕ)
  refine ⟨fun n => V' (e.symm n), fun n => W' (e.symm n), fun n => ?_, fun n => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · simp only [V']; split_ifs
    · exact hU.inter isClosed_closedBall
    · exact isClosed_empty
  · simp only [W']; split_ifs
    · exact hU.inter isClosed_closedBall
    · exact isClosed_empty
  · simp only [V']; split_ifs
    · exact inter_subset_left
    · exact empty_subset _
  · simp only [W']; split_ifs
    · exact inter_subset_left
    · exact empty_subset _
  · simp only [V', W']; split_ifs with h
    · refine (closedBall_disjoint_closedBall ?_).mono inter_subset_right inter_subset_right
      linarith
    · exact disjoint_empty _
  · simp only [V']; split_ifs
    · exact hsmall _ _
    · exact hemp
  · simp only [W']; split_ifs
    · exact hsmall _ _
    · exact hemp
  · intro x hx x' hx' hxx'
    have hδ : 0 < dist x x' := dist_pos.2 hxx'
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (show 0 < dist x x' / (2 * ε) by positivity)
    have hρr : 4 * ρ r < dist x x' := by
      have : ρ r = ε / 2 * (1 / ((r : ℝ) + 1)) := by
        simp only [hρ]; field_simp
      rw [this]
      have h2 : ε / 2 * (1 / ((r : ℝ) + 1)) < ε / 2 * (dist x x' / (2 * ε)) :=
        mul_lt_mul_of_pos_left hr (by positivity)
      have h3 : ε / 2 * (dist x x' / (2 * ε)) = dist x x' / 4 := by
        field_simp; ring
      linarith
    obtain ⟨p, hp⟩ := hd.exists_dist_lt x (hρpos r)
    obtain ⟨q, hq⟩ := hd.exists_dist_lt x' (hρpos r)
    have hpq : 2 * ρ r < dist (d p) (d q) := by
      have := dist_triangle4 x (d p) (d q) x'
      rw [dist_comm (d q) x'] at this
      linarith
    refine ⟨e (p, q, r), ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply, V', hpq, if_true]
      exact ⟨hx, mem_closedBall.2 hp.le⟩
    · simp only [Equiv.symm_apply_apply, W', hpq, if_true]
      exact ⟨hx', mem_closedBall.2 hq.le⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A7. Observation 2.** `Y` is a countable union of closed sets of diameter `≤ ε`. -/
theorem exists_small_closed_cover [SeparableSpace Y] {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ → Set Y, (∀ m, IsClosed (A m)) ∧
      (∀ m, Bornology.IsBounded (A m) ∧ diam (A m) ≤ ε) ∧ ⋃ m, A m = univ := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ => ∅, fun _ => isClosed_empty,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩,
      eq_univ_of_forall fun y => (IsEmpty.false y).elim⟩
  · obtain ⟨d, hd⟩ := exists_dense_seq Y
    refine ⟨fun m => closedBall (d m) (ε / 2), fun m => isClosed_closedBall,
      fun m => ⟨isBounded_closedBall, (diam_closedBall (by positivity)).trans (by linarith)⟩,
      eq_univ_of_forall fun y => ?_⟩
    obtain ⟨m, hm⟩ := hd.exists_dist_lt y (half_pos hε)
    exact mem_iUnion.2 ⟨m, mem_closedBall.2 hm.le⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A8. One level of the Cantor scheme -/
/-- `Fin.snoc s b` determines `s`. -/
theorem snoc_ne_snoc_of_ne {n : ℕ} {s s' : Fin n → Bool} (h : s ≠ s') (b b' : Bool) :
    (Fin.snoc s b : Fin (n + 1) → Bool) ≠ Fin.snoc s' b' := by
  intro hss
  apply h
  have := congrArg Fin.init hss
  rwa [Fin.init_snoc, Fin.init_snoc] at this

/-- The two children of a node are distinct. -/
theorem snoc_false_ne_snoc_true {n : ℕ} (s : Fin n → Bool) :
    (Fin.snoc s false : Fin (n + 1) → Bool) ≠ Fin.snoc s true := by
  intro hss
  have := congrFun hss (Fin.last n)
  simp only [Fin.snoc_last] at this
  exact Bool.false_ne_true this

/-- The splitting half of **A8**, by induction over the finite set `S` of parents already
split: the parents in `S` have been split into two disjoint small closed children by Shinko's
Lemma 1 (A4 + A6), the others still have both children equal to the parent. -/
theorem exists_split_level [SeparableSpace X] {f : X → Y} (hf : Continuous f) {n : ℕ}
    {F : (Fin n → Bool) → Set X} (hFc : ∀ s, IsClosed (F s)) (hF : ¬ IsNullFam f F)
    {ε : ℝ} (hε : 0 < ε) (S : Finset (Fin n → Bool)) :
    ∃ G : (Fin (n + 1) → Bool) → Set X, (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G ∧
      (∀ t, G t ⊆ F (Fin.init t)) ∧
      (∀ s ∈ S, Disjoint (G (Fin.snoc s false)) (G (Fin.snoc s true))) ∧
      (∀ s ∈ S, ∀ b, Bornology.IsBounded (G (Fin.snoc s b)) ∧ diam (G (Fin.snoc s b)) ≤ ε) ∧
      (∀ s ∉ S, ∀ b, G (Fin.snoc s b) = F s) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F ∘ Fin.init, fun t => hFc _, fun h => hF (IsNullFam.of_comp (Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool) h),
      fun t => subset_rfl, fun s hs => absurd hs (Finset.notMem_empty s),
      fun s hs => absurd hs (Finset.notMem_empty s), fun s _ b => ?_⟩
    simp only [comp_apply, Fin.init_snoc]
  | @insert s S hs ih =>
    obtain ⟨G, hGc, hGn, hGsub, hGdisj, hGsmall, hGeq⟩ := ih
    set j : Fin (n + 1) → Bool := Fin.snoc s false with hj
    set k : Fin (n + 1) → Bool := Fin.snoc s true with hk
    have hjk : j ≠ k := snoc_false_ne_snoc_true s
    have hGj : G j = F s := hGeq s hs false
    have hGk : G k = F s := hGeq s hs true
    obtain ⟨V, W, hVc, hWc, hVU, hWU, hVW, hVs, hWs, hcov⟩ := exists_split_cover (hFc s) hε
    have : ∃ m, ¬ IsNullFam f (update (update G j (V m)) k (W m)) := by
      by_contra hcon
      push Not at hcon
      refine hGn (IsNullFam.of_split hf.measurable hjk (hGj.trans hGk.symm)
        (hGj ▸ (hFc s).measurableSet) (fun m => (hVc m).measurableSet)
        (fun m => (hWc m).measurableSet) ?_ hcon)
      rw [hGj]
      exact hcov
    obtain ⟨m, hm⟩ := this
    have hj' : update (update G j (V m)) k (W m) j = V m := by
      rw [update_of_ne hjk, update_self]
    have hk' : update (update G j (V m)) k (W m) k = W m := update_self _ _ _
    have ho : ∀ t, t ≠ j → t ≠ k → update (update G j (V m)) k (W m) t = G t :=
      fun t htj htk => by rw [update_of_ne htk, update_of_ne htj]
    have hos : ∀ s', s' ≠ s → ∀ b,
        update (update G j (V m)) k (W m) (Fin.snoc s' b) = G (Fin.snoc s' b) :=
      fun s' hs' b => ho _ (snoc_ne_snoc_of_ne hs' b false) (snoc_ne_snoc_of_ne hs' b true)
    refine ⟨update (update G j (V m)) k (W m), fun t => ?_, hm, fun t => ?_, fun s' hs' => ?_,
      fun s' hs' b => ?_, fun s' hs' b => ?_⟩
    · by_cases htk : t = k
      · rw [htk, hk']; exact hWc m
      by_cases htj : t = j
      · rw [htj, hj']; exact hVc m
      rw [ho t htj htk]; exact hGc t
    · by_cases htk : t = k
      · rw [htk, hk', hk, Fin.init_snoc]; exact hWU m
      by_cases htj : t = j
      · rw [htj, hj', hj, Fin.init_snoc]; exact hVU m
      rw [ho t htj htk]; exact hGsub t
    · by_cases hss : s' = s
      · subst hss
        rw [← hj, ← hk, hj', hk']
        exact hVW m
      · rw [hos s' hss, hos s' hss]
        exact hGdisj s' (Finset.mem_of_mem_insert_of_ne hs' hss)
    · by_cases hss : s' = s
      · subst hss
        cases b
        · rw [← hj, hj']; exact hVs m
        · rw [← hk, hk']; exact hWs m
      · rw [hos s' hss]
        exact hGsmall s' (Finset.mem_of_mem_insert_of_ne hs' hss) b
    · have hss : s' ≠ s := fun h => hs' (h ▸ Finset.mem_insert_self s S)
      rw [hos s' hss]
      exact hGeq s' (fun h => hs' (Finset.mem_insert_of_mem h)) b

/-- **A8. One level of the Cantor scheme.** -/
theorem exists_next_level [SeparableSpace X] [SeparableSpace Y] {f : X → Y}
    (hf : Continuous f) {n : ℕ} {F : (Fin n → Bool) → Set X} (hFc : ∀ s, IsClosed (F s))
    (hF : ¬ IsNullFam f F) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (Fin (n + 1) → Bool) → Set X, (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G ∧
      (∀ t, G t ⊆ F (Fin.init t)) ∧
      (∀ s : Fin n → Bool, Disjoint (G (Fin.snoc s false)) (G (Fin.snoc s true))) ∧
      (∀ t, Bornology.IsBounded (G t) ∧ diam (G t) ≤ ε) ∧
      ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ ε ∧ ∀ t, G t ⊆ f ⁻¹' A := by
  obtain ⟨G, hGc, hGn, hGsub, hGdisj, hGsmall, -⟩ :=
    exists_split_level hf hFc hF hε Finset.univ
  obtain ⟨A, hAc, hAs, hAcov⟩ := exists_small_closed_cover (Y := Y) hε
  have : ∃ m, ¬ IsNullFam f fun t => G t ∩ f ⁻¹' A m := by
    by_contra hcon
    push Not at hcon
    exact hGn (IsNullFam.of_cover (fun m => (hAc m).measurableSet) hAcov hcon)
  obtain ⟨m, hm⟩ := this
  refine ⟨fun t => G t ∩ f ⁻¹' A m, fun t => (hGc t).inter ((hAc m).preimage hf), hm,
    fun t => inter_subset_left.trans (hGsub t),
    fun s => (hGdisj s (Finset.mem_univ s)).mono inter_subset_left inter_subset_left,
    fun t => ?_, A m, (hAs m).1, (hAs m).2, fun t => inter_subset_right⟩
  have := hGsmall (Fin.init t) (Finset.mem_univ _) (t (Fin.last n))
  rw [Fin.snoc_init_self] at this
  exact ⟨this.1.subset inter_subset_left, (diam_mono inter_subset_left this.1).trans this.2⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A9–A11. The Cantor scheme and the theorem -/
/-- **A9. The Cantor scheme.** -/
theorem exists_cantorScheme [SeparableSpace X] [SeparableSpace Y] {f : X → Y}
    (hf : Continuous f) (h : ¬ InI f univ) :
    ∃ F : (n : ℕ) → (Fin n → Bool) → Set X,
      (∀ n s, IsClosed (F n s)) ∧ (∀ n s, (F n s).Nonempty) ∧
      (∀ n (t : Fin (n + 1) → Bool), F (n + 1) t ⊆ F n (Fin.init t)) ∧
      (∀ n s s', s ≠ s' → Disjoint (F n s) (F n s')) ∧
      (∀ (n : ℕ) s, Bornology.IsBounded (F (n + 1) s) ∧
        diam (F (n + 1) s) ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ 1 / ((n : ℝ) + 1) ∧
        ∀ s, F (n + 1) s ⊆ f ⁻¹' A) := by
  have step : ∀ n (F : {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F}),
      ∃ G : {G : (Fin (n + 1) → Bool) → Set X // (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G},
        (∀ t, G.1 t ⊆ F.1 (Fin.init t)) ∧
        (∀ s : Fin n → Bool, Disjoint (G.1 (Fin.snoc s false)) (G.1 (Fin.snoc s true))) ∧
        (∀ t, Bornology.IsBounded (G.1 t) ∧ diam (G.1 t) ≤ 1 / ((n : ℝ) + 1)) ∧
        ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ 1 / ((n : ℝ) + 1) ∧
          ∀ t, G.1 t ⊆ f ⁻¹' A := by
    intro n F
    obtain ⟨G, hGc, hGn, h1, h2, h3, h4⟩ :=
      exists_next_level hf F.2.1 F.2.2 (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨G, hGc, hGn⟩, h1, h2, h3, h4⟩
  choose next hnext using step
  have h0 : ¬ IsNullFam f (fun _ : Fin 0 → Bool => (univ : Set X)) := fun hn =>
    h (isNullFam_unique_iff.1 hn)
  let L : (n : ℕ) → {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F} := fun n =>
    Nat.rec (motive := fun n => {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F}) ⟨fun _ => univ, fun _ => isClosed_univ, h0⟩ (fun n F => next n F) n
  have hL : ∀ n, L (n + 1) = next n (L n) := fun n => rfl
  have hdisj : ∀ n (s s' : Fin n → Bool), s ≠ s' → Disjoint ((L n).1 s) ((L n).1 s') := by
    intro n
    induction n with
    | zero => intro s s' hss; exact absurd (Subsingleton.elim s s') hss
    | succ n ih =>
      intro t t' htt
      by_cases hinit : Fin.init t = Fin.init t'
      · obtain ⟨s, a, rfl⟩ : ∃ s a, t = Fin.snoc s a := ⟨_, _, (Fin.snoc_init_self t).symm⟩
        obtain ⟨s', a', rfl⟩ : ∃ s a, t' = Fin.snoc s a :=
          ⟨_, _, (Fin.snoc_init_self t').symm⟩
        rw [Fin.init_snoc, Fin.init_snoc] at hinit
        subst hinit
        rw [hL]
        have key := (hnext n (L n)).2.1 s
        cases a <;> cases a'
        · exact absurd rfl htt
        · exact key
        · exact key.symm
        · exact absurd rfl htt
      · rw [hL]
        exact (ih _ _ hinit).mono ((hnext n (L n)).1 t) ((hnext n (L n)).1 t')
  refine ⟨fun n => (L n).1, fun n s => (L n).2.1 s, fun n s => ?_, fun n t => ?_, hdisj,
    fun n s => ?_, fun n => ?_⟩
  · by_contra hne
    exact (L n).2.2 (isNullFam_of_eq_empty (not_nonempty_iff_eq_empty.1 hne))
  · exact (hnext n (L n)).1 t
  · exact (hnext n (L n)).2.2.1 s
  · exact (hnext n (L n)).2.2.2

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A10. A fibre contains a copy of Cantor space.** -/
theorem exists_injective_cantor_in_fiber [CompleteSpace X] [SeparableSpace X]
    [SeparableSpace Y] {f : X → Y} (hf : Continuous f) (h : ¬ InI f univ) :
    ∃ y : Y, ∃ c : (ℕ → Bool) → X, Injective c ∧ ∀ b, f (c b) = y := by
  obtain ⟨F, hFc, hFne, hFsub, hFdisj, hFdiam, hFimg⟩ := exists_cantorScheme hf h
  -- the prefixes of a branch
  let pre : (ℕ → Bool) → (n : ℕ) → Fin n → Bool := fun b n i => b i
  have hnest : ∀ b n, F (n + 1) (pre b (n + 1)) ⊆ F n (pre b n) := fun b n =>
    hFsub n (pre b (n + 1))
  have hanti : ∀ b, Antitone fun n => F (n + 1) (pre b (n + 1)) := fun b =>
    antitone_nat_of_succ_le fun n => hnest b (n + 1)
  have hne : ∀ b, (⋂ n, F (n + 1) (pre b (n + 1))).Nonempty := fun b =>
    Metric.nonempty_iInter_of_nonempty_biInter (fun n => hFc _ _) (fun n => (hFdiam n _).1)
      (fun N => (hFne _ _).mono (subset_iInter₂ fun n hn => hanti b hn))
      (squeeze_zero (fun n => diam_nonneg) (fun n => (hFdiam n _).2)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  choose c hc using hne
  have hcmem : ∀ b n, c b ∈ F (n + 1) (pre b (n + 1)) := fun b n => mem_iInter.1 (hc b) n
  refine ⟨f (c fun _ => false), c, fun b b' hbb => ?_, fun b => ?_⟩
  · by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hpre : pre b (i + 1) ≠ pre b' (i + 1) := fun hp => hi (congrFun hp (Fin.last i))
    have h1 := hcmem b i
    have h2 := hcmem b' i
    rw [← hbb] at h2
    exact disjoint_left.1 (hFdisj (i + 1) _ _ hpre) h1 h2
  · apply dist_le_zero.1
    refine ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_
    obtain ⟨A, hAb, hAd, hAsub⟩ := hFimg n
    exact (dist_le_diam_of_mem hAb (hAsub _ (hcmem b n)) (hAsub _ (hcmem _ n))).trans hAd

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- `ℕ → Bool` is uncountable (Cantor's diagonal argument). -/
theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hg fun i => !(g i i)
  have := congrFun hm m
  cases hgm : g m m <;> simp [hgm] at this

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A11. Shinko's Lusin–Novikov theorem, metric form.** -/
theorem inI_univ_of_countable_fibers [CompleteSpace X] [SeparableSpace X] [SeparableSpace Y]
    {f : X → Y} (hf : Continuous f) (hfib : ∀ y, (f ⁻¹' {y}).Countable) : InI f univ := by
  by_contra h
  obtain ⟨y, c, hc, hcy⟩ := exists_injective_cantor_in_fiber hf h
  have := (hfib y).to_subtype
  apply not_countable_nat_bool
  exact Injective.countable (f := fun b => (⟨c b, hcy b⟩ : f ⁻¹' {y}))
    fun b b' hbb => hc (congrArg Subtype.val hbb)

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
alias inI_univ_of_countable_fibers := CFWPlan.Route.PartA.inI_univ_of_countable_fibers

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route.PartB
/-!
# §B of the Lusin–Novikov route: glue to standard Borel spaces

Proofs of the four §B targets of `Solutions/LN/Blueprint.lean` (section `Glue`), from the metric
form `CFWPlan.Route.inI_univ_of_countable_fibers` (§A11), following the template of Mathlib's
proof of `MeasurableSet.image_of_measurable_injOn`.
-/
/-- §A11 for Polish spaces with their Borel σ-algebras: endow both spaces with complete metrics
(`upgradeIsCompletelyMetrizable`, whose topology is the given one by `replaceTopology`) and
apply the metric form. -/
theorem exists_injOn_cover_of_continuous {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Continuous f)
    (hfib : ∀ y, (f ⁻¹' {y}).Countable) :
    ∃ S : ℕ → Set X, (∀ n, MeasurableSet (S n)) ∧ (∀ n, InjOn f (S n)) ∧ ⋃ n, S n = univ := by
  let := upgradeIsCompletelyMetrizable X
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨S, hS, hcov⟩ := CFWPlan.Route.inI_univ_of_countable_fibers (X := X) (Y := Y) hf hfib
  exact ⟨S, fun n => (hS n).1, fun n => (hS n).2, univ_subset_iff.1 hcov⟩

end CFWPlan.Route.PartB
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route.PartB
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
/-- **B1 = (LN-1).** -/
theorem exists_injOn_cover_of_countable_fibers {f : X → Y} (hf : Measurable f)
    (hfib : ∀ y, (f ⁻¹' {y}).Countable) :
    ∃ S : ℕ → Set X, (∀ n, MeasurableSet (S n)) ∧ (∀ n, InjOn f (S n)) ∧ ⋃ n, S n = univ := by
  obtain ⟨tX, hbX, hpX⟩ := ‹StandardBorelSpace X›.polish
  obtain ⟨tY, hbY, hpY⟩ := ‹StandardBorelSpace Y›.polish
  obtain ⟨t', ht'X, hf', hp'⟩ := hf.exists_continuous
  have hb' : @BorelSpace X t' _ :=
    ⟨by rw [hbX.measurable_eq, borel_eq_borel_of_le hp' hpX ht'X]⟩
  exact @exists_injOn_cover_of_continuous X Y t' hp' _ hb' tY hpY _ hbY f hf' hfib

end CFWPlan.Route.PartB
end
end

/- From BorelGraphMission.CountableProjection. -/

section
set_option autoImplicit false

namespace BorelGraphMission

open Set Function

universe u v

/-- The projection of a Borel set with countable vertical sections is Borel. -/
theorem lusinNovikov_projection {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Set (X × Y)) (hP : MeasurableSet P)
    (hSections : ∀ x : X, ({y : Y | (x, y) ∈ P} : Set Y).Countable) :
    MeasurableSet (Prod.fst '' P) := by
  letI : StandardBorelSpace P := hP.standardBorel
  let g : P → X := fun z => z.val.1
  have hg : Measurable g := measurable_fst.comp measurable_subtype_coe
  have hfib : ∀ x : X, (g ⁻¹' {x}).Countable := by
    intro x
    refine MapsTo.countable_of_injOn (f := fun z : P => z.val.2) (t := {y | (x, y) ∈ P})
      ?_ ?_ (hSections x)
    · intro z hz
      have hfirst : z.val.1 = x := hz
      change (x, z.val.2) ∈ P
      rw [← hfirst]
      exact z.property
    · intro z hz w hw heq
      have hz' : z.val.1 = x := hz
      have hw' : w.val.1 = x := hw
      exact Subtype.ext (Prod.ext (hz'.trans hw'.symm) heq)
  obtain ⟨A, hAm, hAi, hAu⟩ :=
    CFWPlan.Route.PartB.exists_injOn_cover_of_countable_fibers hg hfib
  have hcover : Prod.fst '' P = ⋃ n, g '' A n := by
    rw [← Set.image_iUnion, hAu, Set.image_univ]
    ext x
    exact ⟨fun ⟨z, hz, heq⟩ => ⟨⟨z,hz⟩,heq⟩,
      fun ⟨z,heq⟩ => ⟨z.val,z.property,heq⟩⟩
  rw [hcover]
  exact MeasurableSet.iUnion fun n => (hAm n).image_of_measurable_injOn hg (hAi n)

theorem measurableSet_exists_rel {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : X → Y → Prop) (hR : MeasurableSet {p : X × Y | R p.1 p.2})
    (hSection : ∀ x, {y | R x y}.Countable) :
    MeasurableSet {x : X | ∃ y : Y, R x y} := by
  have h := lusinNovikov_projection {p : X × Y | R p.1 p.2} hR hSection
  convert h using 1
  ext x
  exact ⟨fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩, fun ⟨⟨x',y⟩,hy,heq⟩ => ⟨y,heq ▸ hy⟩⟩

end BorelGraphMission
end

/- From BorelGraphMission.EdgeChildRanks. -/

section
/-! Finite Borel sections can be counted and ranked by a Borel linear order. -/

namespace BorelGraphMission

open Function Set MeasureTheory

universe u v

theorem measurable_sectionNcard {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : X → Y → Prop) (hR : MeasurableSet {p : X × Y | R p.1 p.2})
    (hfin : ∀ x, {y | R x y}.Finite) :
    Measurable (fun x => ({y | R x y} : Set Y).ncard) := by
  classical
  have hthreshold (m : ℕ) : MeasurableSet {x | m ≤ ({y | R x y} : Set Y).ncard} := by
    let W (x : X) (s : Fin m → Y) := (∀ i, R x (s i)) ∧ Injective s
    have hW : MeasurableSet {p : X × (Fin m → Y) | W p.1 p.2} := by
      have hcoords : MeasurableSet {p : X × (Fin m → Y) | ∀ i, R p.1 (p.2 i)} := by
        simpa only [Set.setOf_forall] using
          MeasurableSet.iInter (fun i : Fin m =>
            (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hR)
      have hinj : MeasurableSet {p : X × (Fin m → Y) | Injective p.2} := by
        change MeasurableSet {p : X × (Fin m → Y) |
          ∀ i j : Fin m, p.2 i = p.2 j → i = j}
        simp only [Set.setOf_forall]
        refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
        by_cases h : i = j
        · simp [h]
        · simpa only [h, imp_false] using (measurableSet_eq_fun
            ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd)).compl
      exact hcoords.inter hinj
    have hsections (x : X) : {s | W x s}.Countable := by
      haveI : Finite {y | R x y} := (hfin x).to_subtype
      let p (s : {s | W x s}) (i : Fin m) : {y | R x y} :=
        ⟨s.val i, s.property.1 i⟩
      have hp : Injective p := by
        intro s t h
        exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
      haveI : Finite {s | W x s} := Finite.of_injective p hp
      exact Set.countable_coe_iff.mp inferInstance
    have hproj := measurableSet_exists_rel W hW hsections
    convert hproj using 1
    ext x
    change m ≤ ({y | R x y} : Set Y).ncard ↔ ∃ s, W x s
    haveI : Finite {y | R x y} := (hfin x).to_subtype
    let e : {y | R x y} ≃ Fin (Nat.card {y | R x y}) := Finite.equivFin _
    constructor
    · intro hx
      let q : Fin m → Fin (Nat.card {y | R x y}) := Fin.castLE hx
      let t := e.symm ∘ q
      have ht : Injective t := e.symm.injective.comp (Fin.castLE_injective hx)
      exact ⟨Subtype.val ∘ t, fun i => (t i).property, Subtype.val_injective.comp ht⟩
    · rintro ⟨s, hs, hi⟩
      let t (i : Fin m) : {y | R x y} := ⟨s i, hs i⟩
      have ht : Injective t := fun _ _ h => hi (congrArg Subtype.val h)
      letI : Fintype ({y | R x y} : Set Y) := Fintype.ofFinite _
      have hc := Fintype.card_le_of_injective t ht
      rw [Fintype.card_fin] at hc
      exact hc.trans_eq (Set.fintypeCard_eq_ncard (s := {y | R x y}))
  apply measurable_to_countable'
  intro m
  have h : {x | ({y | R x y} : Set Y).ncard = m} =
      {x | m ≤ ({y | R x y} : Set Y).ncard} \
        {x | m + 1 ≤ ({y | R x y} : Set Y).ncard} := by
    ext x
    change ({y | R x y} : Set Y).ncard = m ↔
      m ≤ ({y | R x y} : Set Y).ncard ∧ ¬m + 1 ≤ ({y | R x y} : Set Y).ncard
    omega
  change MeasurableSet {x | ({y | R x y} : Set Y).ncard = m}
  rw [h]
  exact (hthreshold m).diff (hthreshold (m + 1))

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

noncomputable def earlierInFiber (f : X → X) (x : X) : Set X :=
  {z | f z = f x ∧ embeddingReal X z < embeddingReal X x}

noncomputable def childRank (f : X → X) (x : X) : ℕ :=
  (earlierInFiber f x).ncard

theorem childRank_measurable (f : X → X) (hf : Measurable f) {k : ℕ}
    (hk : FiberBound f k) : Measurable (childRank f) := by
  apply measurable_sectionNcard
  · exact
      (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst)).inter
        (measurableSet_lt ((measurable_embeddingReal X).comp measurable_snd)
          ((measurable_embeddingReal X).comp measurable_fst))
  · intro x
    exact (Set.finite_of_encard_le_coe (hk (f x))).subset fun _ h => h.1

theorem childRank_lt (f : X → X) {k : ℕ} (hk : FiberBound f k) (x : X) :
    childRank f x < k := by
  have hfin := Set.finite_of_encard_le_coe (hk (f x))
  have hsub : earlierInFiber f x ⊂ {z | f z = f x} :=
    (Set.ssubset_iff_of_subset (fun _ h => h.1)).mpr ⟨x, rfl, fun h => lt_irrefl _ h.2⟩
  exact (Set.ncard_lt_ncard hsub hfin).trans_le
    (Set.encard_le_coe_iff_finite_ncard_le.mp (hk (f x))).2

theorem childRank_injOn (f : X → X) {k : ℕ} (hk : FiberBound f k) (v : X) :
    InjOn (childRank f) {x | f x = v} := by
  have hlt (x y : X) (hxy : f x = f y) (he : embeddingReal X x < embeddingReal X y) :
      childRank f x < childRank f y := by
    have hmono : earlierInFiber f x ⊆ earlierInFiber f y := by
      intro z hz
      exact ⟨hz.1.trans hxy, hz.2.trans he⟩
    have hsub : earlierInFiber f x ⊂ earlierInFiber f y :=
      (Set.ssubset_iff_of_subset hmono).mpr ⟨x, ⟨hxy, he⟩, fun hz => lt_irrefl _ hz.2⟩
    have hfin := (Set.finite_of_encard_le_coe (hk (f y))).subset
      (fun z (hz : z ∈ earlierInFiber f y) => hz.1)
    exact Set.ncard_lt_ncard hsub hfin
  intro x hx y hy h
  have hxy : f x = f y := Eq.trans hx hy.symm
  rcases lt_trichotomy (embeddingReal X x) (embeddingReal X y) with hltxy | heq | hltyx
  · exact ((hlt x y hxy hltxy).ne h).elim
  · exact (measurableEmbedding_embeddingReal X).injective heq
  · exact ((hlt y x hxy.symm hltyx).ne h.symm).elim

end BorelGraphMission
end

/- From BorelGraphMission.EdgeSum. -/

section
/-! Measurable combination of the edge palettes of a finite family of maps. -/

namespace BorelGraphMission

universe u

variable {X : Type u} {n : ℕ}

abbrev singleMapDigraph (f : X → X) : Digraph X :=
  mapDigraph (fun _ : Fin 1 => f)

theorem singleMapDigraph_adj (f : X → X) (x y : X) :
    (singleMapDigraph f).Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := by
  constructor
  · rintro (⟨hne, _, h⟩ | ⟨hne, _, h⟩)
    · exact ⟨hne, .inl h⟩
    · exact ⟨hne.symm, .inr h⟩
  · rintro ⟨hne, h | h⟩
    · exact .inl ⟨hne, 0, h⟩
    · exact .inr ⟨hne.symm, 0, h⟩

private def supported (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) : Prop :=
  f i e.val.1 = e.val.2 ∨ f i e.val.2 = e.val.1

private theorem supported_swap (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) :
    supported f i (orderedEdgeSwap (mapDigraph f) e) ↔ supported f i e :=
  or_comm

private theorem edges_ne (D : Digraph X) (e : OrderedEdge D) : e.val.1 ≠ e.val.2 := by
  intro he
  have hh : D.Arc e.val.2 e.val.2 ∨ D.Arc e.val.2 e.val.2 := by
    simpa only [Digraph.Adj, he] using e.property
  exact D.loopless _ (hh.elim id id)

private theorem exists_supported (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    ∃ i, supported f i e := by
  rcases e.property with ⟨_, i, h⟩ | ⟨_, i, h⟩
  · exact ⟨i, .inl h⟩
  · exact ⟨i, .inr h⟩

private noncomputable def generators (f : Fin n → X → X)
    (e : OrderedEdge (mapDigraph f)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => supported f i e)

private theorem generators_mem (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) (i : Fin n) :
    i ∈ generators f e ↔ supported f i e := by
  classical
  simp [generators]

private theorem generators_nonempty (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    (generators f e).Nonempty := by
  obtain ⟨i, hi⟩ := exists_supported f e
  exact ⟨i, (generators_mem f e i).2 hi⟩

private noncomputable def label (f : Fin n → X → X)
    (e : OrderedEdge (mapDigraph f)) : Fin n :=
  (generators f e).min' (generators_nonempty f e)

private theorem label_supported (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    supported f (label f e) e :=
  (generators_mem f e _).mp (Finset.min'_mem _ _)

private theorem label_min (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f))
    (i : Fin n) (hi : supported f i e) : label f e ≤ i :=
  Finset.min'_le _ _ ((generators_mem f e i).mpr hi)

private theorem label_eq_iff (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) (i : Fin n) :
    label f e = i ↔ supported f i e ∧ ∀ j < i, ¬ supported f j e := by
  constructor
  · rintro rfl
    exact ⟨label_supported f e, fun j hlt hj => (not_lt_of_ge (label_min f e j hj)) hlt⟩
  · rintro ⟨hi, hmin⟩
    exact le_antisymm (label_min f e i hi) (le_of_not_gt
      (fun hlt => hmin _ hlt (label_supported f e)))

private theorem label_swap (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    label f (orderedEdgeSwap (mapDigraph f) e) = label f e := by
  apply (label_eq_iff f _ _).mpr
  refine ⟨(supported_swap f _ e).mpr (label_supported f e), ?_⟩
  exact fun j hlt hj => (not_lt_of_ge (label_min f e j ((supported_swap f j e).mp hj))) hlt

variable [MeasurableSpace X] [StandardBorelSpace X]

private theorem measurableSet_supported (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (i : Fin n) :
    MeasurableSet {e : OrderedEdge (mapDigraph f) | supported f i e} := by
  have h₁ : Measurable (fun e : OrderedEdge (mapDigraph f) => e.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have h₂ : Measurable (fun e : OrderedEdge (mapDigraph f) => e.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  exact (measurableSet_eq_fun ((hf i).comp h₁) h₂).union
    (measurableSet_eq_fun ((hf i).comp h₂) h₁)

private theorem measurableSet_label_fiber (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (i : Fin n) :
    MeasurableSet {e : OrderedEdge (mapDigraph f) | label f e = i} := by
  classical
  have hfiber :
      {e : OrderedEdge (mapDigraph f) | label f e = i} =
        {e | supported f i e} ∩
          ⋂ j : Fin n, if j < i then {e | supported f j e}ᶜ else Set.univ := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, label_eq_iff]
    rw [and_congr_right_iff]
    intro _
    constructor
    · intro h j
      by_cases hlt : j < i
      · simpa only [hlt, if_true, Set.mem_compl_iff, Set.mem_setOf_eq] using h j hlt
      · simp [hlt]
    · intro h j hlt
      simpa only [hlt, if_true, Set.mem_compl_iff, Set.mem_setOf_eq] using h j
  rw [hfiber]
  refine (measurableSet_supported f hf i).inter (MeasurableSet.iInter ?_)
  intro j
  split_ifs
  · exact (measurableSet_supported f hf j).compl
  · exact MeasurableSet.univ

private def toSingleEdge (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) (he : supported f i e) :
    OrderedEdge (singleMapDigraph (f i)) :=
  ⟨e.val, (singleMapDigraph_adj _ _ _).mpr ⟨edges_ne _ e, he⟩⟩

/-- Choose the least generator of each unordered edge and use its own palette. -/
theorem edge_coloring_of_single_colorings (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (p : Fin n → ℕ) (hcolor : ∀ i, HasBorelEdgeColoring (singleMapDigraph (f i)) (p i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, p i) := by
  classical
  choose c hcM hcSym hcProper using hcolor
  let L : OrderedEdge (mapDigraph f) → Σ i : Fin n, Fin (p i) :=
    fun e => ⟨label f e, c (label f e) (toSingleEdge f (label f e) e (label_supported f e))⟩
  have L_on (e : OrderedEdge (mapDigraph f)) (i : Fin n) (h : label f e = i) :
      L e = ⟨i, c i (toSingleEdge f i e (h ▸ label_supported f e))⟩ := by
    subst i
    rfl
  let col : (Σ i : Fin n, Fin (p i)) ≃ Fin (∑ i, p i) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)
  refine ⟨col ∘ L, ?_, ?_, ?_⟩
  · apply measurable_to_countable'
    intro a
    let i := (col.symm a).1
    let b : Fin (p i) := (col.symm a).2
    let S := {e : OrderedEdge (mapDigraph f) | label f e = i}
    let E : S → OrderedEdge (singleMapDigraph (f i)) :=
      fun e => toSingleEdge f i e.val (e.property ▸ label_supported f e.val)
    have hE : Measurable E := by
      change Measurable fun e : S =>
        (⟨e.val.val, (E e).property⟩ : {p : X × X // (singleMapDigraph (f i)).Adj p.1 p.2})
      exact (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hS : MeasurableSet S := measurableSet_label_fiber f hf i
    have hpre : ((col ∘ L) ⁻¹' {a}) = Subtype.val '' ((c i ∘ E) ⁻¹' {b}) := by
      ext e
      constructor
      · intro he
        change col (L e) = a at he
        have hL : L e = col.symm a := by rw [← he, Equiv.symm_apply_apply]
        have hl : label f e = i := congrArg Sigma.fst hL
        refine ⟨⟨e, hl⟩, ?_, rfl⟩
        change c i (toSingleEdge f i e _) = (col.symm a).2
        have htarget : col.symm a = (⟨i, b⟩ : Σ i : Fin n, Fin (p i)) := rfl
        exact eq_of_heq ((Sigma.mk.inj_iff.mp ((L_on e i hl).symm.trans
          (hL.trans htarget))).2)
      · rintro ⟨⟨e, he⟩, h, rfl⟩
        change col (L e) = a
        apply col.symm.injective
        rw [Equiv.symm_apply_apply]
        change label f e = i at he
        change c i (toSingleEdge f i e _) = (col.symm a).2 at h
        rw [L_on e i he, h]
    rw [hpre]
    exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr
      ((hcM i).comp hE (measurableSet_singleton b))
  · intro e
    apply congrArg col
    change L (orderedEdgeSwap (mapDigraph f) e) = L e
    have hp := L_on (orderedEdgeSwap (mapDigraph f) e) (label f e) (label_swap f e)
    exact hp.trans (congrArg (Sigma.mk (label f e)) (hcSym _ (toSingleEdge f _ e _)))
  · intro x y z hxy hxz hne he
    have hL := col.injective he
    let e : OrderedEdge (mapDigraph f) := ⟨(x,y), hxy⟩
    let e' : OrderedEdge (mapDigraph f) := ⟨(x,z), hxz⟩
    change L e = L e' at hL
    have hidx : label f e = label f e' := congrArg Sigma.fst hL
    let i := label f e
    have h₁ : supported f i e := label_supported f e
    have h₂ : supported f i e' := by
      change supported f (label f e) e'
      rw [hidx]
      exact label_supported f e'
    have heq : (Sigma.mk i (c i (toSingleEdge f i e h₁)) : Σ i : Fin n, Fin (p i)) =
        Sigma.mk i (c i (toSingleEdge f i e' h₂)) :=
      (L_on e i rfl).symm.trans (hL.trans (L_on e' i hidx.symm))
    exact hcProper i x y z (toSingleEdge f i e h₁).property
      (toSingleEdge f i e' h₂).property hne (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)

end BorelGraphMission
end

/- From BorelGraphMission.EdgeLineGraph. -/

section
/-! Color the edges of a graph of degree at most two by coloring its line graph. -/

namespace BorelGraphMission

open Function Set MeasureTheory

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

omit [StandardBorelSpace X] in
theorem Digraph.adj_measurableSet (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet {p : X × X | D.Adj p.1 p.2} :=
  hD.union (measurable_swap hD)

theorem singleMapDigraph_borel (f : X → X) (hf : Measurable f) :
    (singleMapDigraph f).IsBorel := by
  have h : {p : X × X | (singleMapDigraph f).Arc p.1 p.2} =
      {p : X × X | p.1 ≠ p.2} ∩ {p : X × X | f p.1 = p.2} := by
    ext p
    exact ⟨fun ⟨hne, _, heq⟩ => ⟨hne, heq⟩, fun ⟨hne, heq⟩ => ⟨hne, 0, heq⟩⟩
  rw [Digraph.IsBorel, h]
  exact (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
    (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)

private def increasingEdges (D : Digraph X) : Set (X × X) :=
  {p | D.Adj p.1 p.2 ∧ embeddingReal X p.1 < embeddingReal X p.2}

private theorem increasingEdges_measurable (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet (increasingEdges D) :=
  (D.adj_measurableSet hD).inter
    (measurableSet_lt ((measurable_embeddingReal X).comp measurable_fst)
      ((measurable_embeddingReal X).comp measurable_snd))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem orderedEndpoints_ne (D : Digraph X) (e : OrderedEdge D) :
    e.val.1 ≠ e.val.2 := by
  intro h
  have he : D.Adj e.val.2 e.val.2 := h ▸ e.property
  rcases he with h | h <;> exact D.loopless _ h

private noncomputable def increasingEdge (D : Digraph X)
    (e : OrderedEdge D) : increasingEdges D :=
  if h : embeddingReal X e.val.1 < embeddingReal X e.val.2 then
    ⟨e.val, e.property, h⟩
  else
    ⟨e.val.swap, e.property.symm,
      lt_of_le_of_ne (le_of_not_gt h) (fun he =>
        orderedEndpoints_ne D e ((measurableEmbedding_embeddingReal X).injective he.symm))⟩

private theorem increasingEdge_measurable (D : Digraph X) :
    Measurable (increasingEdge D) := by
  apply Measurable.subtype_mk
  have he : (fun e : OrderedEdge D => (increasingEdge D e).val) =
      (fun e : OrderedEdge D =>
        if embeddingReal X e.val.1 < embeddingReal X e.val.2 then e.val else e.val.swap) := by
    funext e
    unfold increasingEdge
    split <;> simp_all
  change Measurable (fun e : OrderedEdge D => (increasingEdge D e).val)
  rw [he]
  apply Measurable.ite
  · have hm : Measurable (Subtype.val : OrderedEdge D → X × X) := measurable_subtype_coe
    exact measurableSet_lt ((measurable_embeddingReal X).comp hm.fst)
      ((measurable_embeddingReal X).comp hm.snd)
  · exact measurable_subtype_coe
  · exact measurable_swap.comp measurable_subtype_coe

private theorem increasingEdge_swap (D : Digraph X) (e : OrderedEdge D) :
    increasingEdge D (orderedEdgeSwap D e) = increasingEdge D e := by
  unfold increasingEdge
  by_cases h : embeddingReal X e.val.1 < embeddingReal X e.val.2
  · erw [dif_neg (not_lt_of_gt h), dif_pos h]
    exact Subtype.ext rfl
  · have hr : embeddingReal X e.val.2 < embeddingReal X e.val.1 :=
      lt_of_le_of_ne (le_of_not_gt h) (fun he =>
        orderedEndpoints_ne D e ((measurableEmbedding_embeddingReal X).injective he.symm))
    erw [dif_pos hr, dif_neg h]
    exact Subtype.ext rfl

private def incident (D : Digraph X) (x : X) (e : increasingEdges D) : Prop :=
  e.val.1 = x ∨ e.val.2 = x

private theorem incident_increasingEdge (D : Digraph X) (e : OrderedEdge D) (x : X) :
    incident D x (increasingEdge D e) ↔ e.val.1 = x ∨ e.val.2 = x := by
  unfold increasingEdge
  split_ifs
  · rfl
  · exact or_comm

private def lineDigraph (D : Digraph X) : Digraph (increasingEdges D) where
  Arc e e' := e ≠ e' ∧ (incident D e.val.1 e' ∨ incident D e.val.2 e')
  loopless _ h := h.1 rfl

private theorem lineDigraph_borel (D : Digraph X) : (lineDigraph D).IsBorel := by
  have hp : Measurable (Subtype.val : increasingEdges D → X × X) := measurable_subtype_coe
  have hl := hp.comp (measurable_fst : Measurable (Prod.fst : increasingEdges D × increasingEdges D → _))
  have hr := hp.comp (measurable_snd : Measurable (Prod.snd : increasingEdges D × increasingEdges D → _))
  change MeasurableSet {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2 ∧
    ((p.2.val.1 = p.1.val.1 ∨ p.2.val.2 = p.1.val.1) ∨
      (p.2.val.1 = p.1.val.2 ∨ p.2.val.2 = p.1.val.2))}
  have hneq : MeasurableSet {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2} := by
    have h : {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2} =
      {p : increasingEdges D × increasingEdges D | p.1.val ≠ p.2.val} := by
      ext p
      exact not_congr ⟨congrArg Subtype.val, Subtype.ext⟩
    rw [h]
    exact (measurableSet_eq_fun hl hr).compl
  exact hneq.inter
    (((measurableSet_eq_fun hr.fst hl.fst).union (measurableSet_eq_fun hr.snd hl.fst)).union
      ((measurableSet_eq_fun hr.fst hl.snd).union (measurableSet_eq_fun hr.snd hl.snd)))

private theorem sameIncreasingEdge (D : Digraph X) (e e' : increasingEdges D)
    (h : e.val = e'.val ∨ e.val = e'.val.swap) : e = e' := by
  rcases h with h | h
  · exact Subtype.ext h
  · have hl := e.property.2
    rw [h] at hl
    exact (not_lt_of_gt e'.property.2 hl).elim

private noncomputable def otherEndpoint (D : Digraph X) (x : X) (e : increasingEdges D) : X := by
  classical
  exact if e.val.1 = x then e.val.2 else e.val.1

private theorem otherEndpoint_adj (D : Digraph X) (x : X) (e : increasingEdges D)
    (he : incident D x e) : D.Adj x (otherEndpoint D x e) := by
  unfold otherEndpoint
  split_ifs with hx
  · exact hx ▸ e.property.1
  · exact (he.resolve_left hx) ▸ e.property.1.symm

private theorem otherEndpoint_eq (D : Digraph X) (x : X) (e : increasingEdges D)
    (he : incident D x e) :
    e.val = (x, otherEndpoint D x e) ∨ e.val = (otherEndpoint D x e, x) := by
  unfold otherEndpoint
  split_ifs with hx
  · exact .inl (Prod.ext hx rfl)
  · exact .inr (Prod.ext rfl (he.resolve_left hx))

private theorem otherEndpoint_of_pair (D : Digraph X) (x y : X) (hxy : D.Adj x y) :
    otherEndpoint D x (increasingEdge D ⟨(x,y),hxy⟩) = y := by
  by_cases h : embeddingReal X x < embeddingReal X y
  · unfold increasingEdge
    erw [dif_pos h]
    simp [otherEndpoint]
  · unfold increasingEdge
    erw [dif_neg h]
    have hne := (orderedEndpoints_ne D ⟨(x,y),hxy⟩).symm
    simp [otherEndpoint, hne]

private theorem otherEndpoint_inj (D : Digraph X) (x : X) :
    InjOn (otherEndpoint D x) {e | incident D x e} := by
  intro a ha b hb he
  apply sameIncreasingEdge
  have h₁ := otherEndpoint_eq D x a ha
  have h₂ := otherEndpoint_eq D x b hb
  rw [he] at h₁
  rcases h₁ with ha' | ha' <;> rcases h₂ with hb' | hb'
  · exact .inl (ha'.trans hb'.symm)
  · exact .inr (ha'.trans (congrArg Prod.swap hb').symm)
  · exact .inr (ha'.trans (congrArg Prod.swap hb').symm)
  · exact .inl (ha'.trans hb'.symm)

private theorem lineDigraph_degree_two (D : Digraph X)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ 2)
    (e : increasingEdges D) :
    ({e' | (lineDigraph D).Adj e e'} : Set (increasingEdges D)).encard ≤ 2 := by
  let halves (x : X) : Set (increasingEdges D) := {e' | incident D x e' ∧ e ≠ e'}
  have hcard (x : X) (hx : incident D x e) : (halves x).encard ≤ 1 := by
    let S : Set X := {y | D.Adj x y}
    let a := otherEndpoint D x e
    have ha : a ∈ S := otherEndpoint_adj D x e hx
    have hMap : Set.MapsTo (otherEndpoint D x) (halves x) (S \ {a}) := by
      intro e' he
      have hneq : otherEndpoint D x e' ≠ a :=
        fun h => he.2 ((otherEndpoint_inj D x he.1 hx h).symm)
      exact ⟨otherEndpoint_adj D x e' he.1, hneq⟩
    calc
      (halves x).encard ≤ (S \ {a}).encard :=
        Set.encard_le_encard_of_injOn hMap ((otherEndpoint_inj D x).mono fun _ h => h.1)
      _ = S.encard - 1 := Set.encard_diff_singleton_of_mem ha
      _ ≤ 1 := by
        have hs : S.encard - 1 ≤ 2 - 1 := tsub_le_tsub_right (hDegree x) 1
        simpa using hs
  have hSub : {e' | (lineDigraph D).Adj e e'} ⊆ halves e.val.1 ∪ halves e.val.2 := by
    intro e' he
    rcases he with ⟨hn, hl | hr⟩ | ⟨hn, hl | hr⟩
    · exact .inl ⟨hl, hn⟩
    · exact .inr ⟨hr, hn⟩
    · rcases hl with h | h
      · exact .inl ⟨.inl h.symm, hn.symm⟩
      · exact .inr ⟨.inl h.symm, hn.symm⟩
    · rcases hr with h | h
      · exact .inl ⟨.inr h.symm, hn.symm⟩
      · exact .inr ⟨.inr h.symm, hn.symm⟩
  calc
    _ ≤ (halves e.val.1 ∪ halves e.val.2).encard := Set.encard_le_encard hSub
    _ ≤ (halves e.val.1).encard + (halves e.val.2).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (hcard _ (.inl rfl)) (hcard _ (.inr rfl))
    _ = 2 := by decide

theorem edge_coloring_three_of_degreeTwo
    (hKST : ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
      (D : Digraph Y), D.IsBorel → (d : ℕ) →
        (∀ x : Y, ({y : Y | D.Adj x y} : Set Y).encard ≤ d) → D.HasColoring (d + 1))
    (D : Digraph X) (hD : D.IsBorel)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ 2) :
    HasBorelEdgeColoring D 3 := by
  letI : StandardBorelSpace (increasingEdges D) := (increasingEdges_measurable D hD).standardBorel
  obtain ⟨c, hm, hc⟩ := hKST (lineDigraph D) (lineDigraph_borel D) 2 (lineDigraph_degree_two D hDegree)
  have hcm : Measurable c := measurable_to_countable' hm
  refine ⟨c ∘ increasingEdge D, hcm.comp (increasingEdge_measurable D), ?_, ?_⟩
  · intro e
    change c (increasingEdge D (orderedEdgeSwap D e)) = c (increasingEdge D e)
    rw [increasingEdge_swap]
  · intro x y z hxy hxz hne
    let e := increasingEdge D ⟨(x,y), hxy⟩
    let e' := increasingEdge D ⟨(x,z), hxz⟩
    change c e ≠ c e'
    apply hc e e'
    have hx : incident D x e := (incident_increasingEdge D _ _).mpr (.inl rfl)
    have hx' : incident D x e' := (incident_increasingEdge D _ _).mpr (.inl rfl)
    have hy : otherEndpoint D x e = y := otherEndpoint_of_pair D x y hxy
    have hz : otherEndpoint D x e' = z := otherEndpoint_of_pair D x z hxz
    refine ⟨fun h => hne (hy.symm.trans ((congrArg (otherEndpoint D x) h).trans hz)), ?_⟩
    rcases hx with h | h
    · exact .inl (h.symm ▸ hx')
    · exact .inr (h.symm ▸ hx')

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem singleMapDigraph_degree_le_two (f : X → X) (hf : Injective f) (x : X) :
    ({y | (singleMapDigraph f).Adj x y} : Set X).encard ≤ 2 := by
  have hb : ({y | f y = x} : Set X).encard ≤ 1 :=
    Set.encard_le_one_iff.mpr (fun _ _ hy hz => hf (hy.trans hz.symm))
  have hSub : {y | (singleMapDigraph f).Adj x y} ⊆ {f x} ∪ {y | f y = x} := by
    intro y hy
    rcases ((singleMapDigraph_adj f x y).mp hy).2 with h | h
    · exact .inl h.symm
    · exact .inr h
  calc
    _ ≤ ({f x} ∪ {y | f y = x} : Set X).encard := Set.encard_le_encard hSub
    _ ≤ ({f x} : Set X).encard + ({y | f y = x} : Set X).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (by simp) hb
    _ = 2 := by decide

end BorelGraphMission
end

/- From BorelGraphMission.EdgeBoundary. -/

section
/-! Extend a proper coloring across the edges entering a forward-invariant set. -/

namespace BorelGraphMission

open Function Set MeasureTheory
open scoped Classical

universe u

namespace EdgeBoundary

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {k : ℕ} {f : X → X} {S : Set X}

def coreMap (hS : MapsTo f S S) (x : S) : S := ⟨f x.val, hS x.property⟩

omit [StandardBorelSpace X] in
theorem coreMap_measurable (hS : MapsTo f S S) (hf : Measurable f) :
    Measurable (coreMap hS) :=
  (hf.comp measurable_subtype_coe).subtype_mk

def Entry (f : X → X) (S : Set X) : Set X := {x | x ∉ S ∧ f x ∈ S}

omit [StandardBorelSpace X] in
theorem entry_measurable (hf : Measurable f) (hS : MeasurableSet S) :
    MeasurableSet (Entry f S) := hS.compl.inter (hf hS)

def entryParent (x : Entry f S) : S := ⟨f x.val, x.property.2⟩

omit [StandardBorelSpace X] in
theorem entryParent_measurable (hf : Measurable f) :
    Measurable (entryParent : Entry f S → S) :=
  (hf.comp measurable_subtype_coe).subtype_mk

abbrev CoreEdge (hS : MapsTo f S S) := OrderedEdge (singleMapDigraph (coreMap hS))

def CoreNeighbors (hS : MapsTo f S S) (v : S) : Set S :=
  {w | (singleMapDigraph (coreMap hS)).Adj v w}

def coreUses (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v : S) (a : Fin (k+1)) : Prop :=
  ∃ w : S, ∃ h : w ∈ CoreNeighbors hS v, c ⟨(v,w),h⟩ = a

theorem coreUses_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) (a : Fin (k+1)) :
    MeasurableSet {v | coreUses hS c v a} := by
  letI : StandardBorelSpace S := hSm.standardBorel
  let D := singleMapDigraph (coreMap hS)
  let T : Set (S × S) := {p | D.Adj p.1 p.2}
  have hTm : MeasurableSet T :=
    D.adj_measurableSet (singleMapDigraph_borel _ (coreMap_measurable hS hf))
  let P (v w : S) := ∃ h : w ∈ CoreNeighbors hS v, c ⟨(v,w),h⟩ = a
  apply measurableSet_exists_rel P
  · have he : {p : S × S | P p.1 p.2} =
        Subtype.val '' {e : T | c e = a} := by
      ext p
      exact ⟨fun ⟨h, hc⟩ => ⟨⟨p,h⟩, hc, rfl⟩,
        fun ⟨⟨q,hq⟩, hcol, he⟩ => by
          change q = p at he
          subst q
          exact ⟨hq, hcol⟩⟩
    rw [he]
    exact (MeasurableEmbedding.subtype_coe hTm).measurableSet_image.mpr
      (hc (measurableSet_singleton a))
  · intro v
    have hn : (CoreNeighbors hS v).Finite := by
      have h : CoreNeighbors hS v ⊆ {coreMap hS v} ∪
          Subtype.val ⁻¹' ({w | f w = v.val} : Set X) := by
        intro w hw
        rcases ((singleMapDigraph_adj (coreMap hS) v w).mp hw).2 with he | he
        · exact .inl he.symm
        · exact .inr (congrArg Subtype.val he)
      exact ((Set.finite_singleton _).union
        ((Set.finite_of_encard_le_coe (hbound v.val)).preimage Subtype.val_injective.injOn)).subset h
    exact hn.countable.mono fun _ hw => hw.choose

def External (f : X → X) (S : Set X) (v : X) : Set X := {x | x ∉ S ∧ f x = v}

noncomputable def externalEarlier (f : X → X) (S : Set X) (x : X) : Set X :=
  External f S (f x) ∩ {y | embeddingReal X y < embeddingReal X x}

noncomputable def externalRank (f : X → X) (S : Set X) (x : X) : ℕ :=
  (externalEarlier f S x).ncard

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem external_finite (hbound : FiberBound f k) (v : X) : (External f S v).Finite :=
  (Set.finite_of_encard_le_coe (hbound v)).subset fun _ h => h.2

theorem externalRank_lt (hbound : FiberBound f k) {x : X} (hx : x ∉ S) :
    externalRank f S x < (External f S (f x)).ncard := by
  have hh : externalEarlier f S x ⊂ External f S (f x) :=
    (Set.ssubset_iff_of_subset Set.inter_subset_left).mpr
      ⟨x, ⟨hx, rfl⟩, fun h => lt_irrefl (embeddingReal X x) h.2⟩
  exact Set.ncard_lt_ncard hh (external_finite hbound _)

theorem externalRank_injOn (hbound : FiberBound f k) (v : X) :
    InjOn (externalRank f S) (External f S v) := by
  have hlt (x y : X) (hx : x ∉ S) (hxy : f x = f y) (he : embeddingReal X x < embeddingReal X y) :
      externalRank f S x < externalRank f S y := by
    have hmono : externalEarlier f S x ⊆ externalEarlier f S y := by
      intro z hz
      exact ⟨⟨hz.1.1, hz.1.2.trans hxy⟩, hz.2.trans he⟩
    have hsub : externalEarlier f S x ⊂ externalEarlier f S y :=
      (Set.ssubset_iff_of_subset hmono).mpr
        ⟨x, ⟨⟨hx, hxy⟩, he⟩, fun hz => lt_irrefl (embeddingReal X x) hz.2⟩
    exact Set.ncard_lt_ncard hsub
      ((external_finite hbound (S := S) (f y)).subset Set.inter_subset_left)
  intro x hx y hy h
  have hxy : f x = f y := Eq.trans hx.2 hy.2.symm
  rcases lt_trichotomy (embeddingReal X x) (embeddingReal X y) with hltxy | heq | hltyx
  · exact ((hlt x y hx.1 hxy hltxy).ne h).elim
  · exact (measurableEmbedding_embeddingReal X).injective heq
  · exact ((hlt y x hy.1 hxy.symm hltyx).ne h.symm).elim

theorem externalRank_measurable (hf : Measurable f) (hSm : MeasurableSet S)
    (hbound : FiberBound f k) : Measurable (externalRank f S) := by
  apply measurable_sectionNcard
  · exact ((measurable_snd hSm.compl).inter
      (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst))).inter
        (measurableSet_lt ((measurable_embeddingReal X).comp measurable_snd)
          ((measurable_embeddingReal X).comp measurable_fst))
  · intro x
    exact (external_finite hbound (S := S) (f x)).subset Set.inter_subset_left

noncomputable def usedMask (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (v : S) (a : Fin (k+1)) : Bool :=
  decide (coreUses hS c v a)

theorem usedMask_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) : Measurable (usedMask hS c) := by
  apply measurable_pi_iff.mpr
  intro a
  have hm := coreUses_measurable hS hSm hf hbound c hc a
  apply measurable_to_bool
  simpa [Set.preimage, usedMask] using hm

def availableColors {q : ℕ} (m : Fin q → Bool) : Finset (Fin q) :=
  Finset.univ.filter (fun a => m a = false)

private noncomputable def chooseColor (m : Fin (k+1) → Bool) (r : ℕ) : Fin (k+1) :=
  if h : r < (availableColors m).card then
    (Finset.orderIsoOfFin (availableColors m) rfl ⟨r,h⟩).val
  else 0

private theorem chooseColor_available {m : Fin (k+1) → Bool} {r : ℕ}
    (hr : r < (availableColors m).card) :
    m (chooseColor m r) = false := by
  unfold chooseColor
  rw [dif_pos hr]
  exact (Finset.mem_filter.mp
    (Finset.orderIsoOfFin (availableColors m) rfl ⟨r,hr⟩).property).2

private theorem chooseColor_injective {m : Fin (k+1) → Bool} {r s : ℕ}
    (hr : r < (availableColors m).card) (hs : s < (availableColors m).card)
    (h : chooseColor m r = chooseColor m s) : r = s := by
  unfold chooseColor at h
  rw [dif_pos hr, dif_pos hs] at h
  exact congrArg Fin.val ((Finset.orderIsoOfFin (availableColors m) rfl).injective (Subtype.ext h))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreUses_encard (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v : S) :
    ({a | coreUses hS c v a} : Set (Fin (k+1))).encard ≤ (CoreNeighbors hS v).encard := by
  let g (w : CoreNeighbors hS v) : Fin (k+1) := c ⟨(v,w.val),w.property⟩
  have he : {a | coreUses hS c v a} = Set.range g := by
    ext a
    exact ⟨fun ⟨w,h,e⟩ => ⟨⟨w,h⟩,e⟩, fun ⟨w,e⟩ => ⟨w.val,w.property,e⟩⟩
  rw [he, ← Set.image_univ]
  exact (Set.encard_image_le _ _).trans_eq (Set.encard_univ _)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem totalNeighbor_bound (hS : MapsTo f S S) (hbound : FiberBound f k) (v : S) :
    (CoreNeighbors hS v).encard + (External f S v.val).encard ≤ (k+1 : ℕ) := by
  let C := (Subtype.val : S → X) '' CoreNeighbors hS v
  have hC : C.encard = (CoreNeighbors hS v).encard :=
    Subtype.val_injective.encard_image _
  have hD : Disjoint C (External f S v.val) := by
    rw [Set.disjoint_left]
    intro x hx he
    obtain ⟨w,_,rfl⟩ := hx
    exact he.1 w.property
  have hsub : C ∪ External f S v.val ⊆ {f v.val} ∪ {x | f x = v.val} := by
    rintro x (⟨w,hw,rfl⟩ | hx)
    · rcases ((singleMapDigraph_adj (coreMap hS) v w).mp hw).2 with h | h
      · exact .inl (congrArg Subtype.val h.symm)
      · exact .inr (congrArg Subtype.val h)
    · exact .inr hx.2
  calc
    _ = (C ∪ External f S v.val).encard := by rw [Set.encard_union_eq hD, hC]
    _ ≤ ({f v.val} ∪ {x | f x = v.val}).encard := Set.encard_le_encard hsub
    _ ≤ ({f v.val} : Set X).encard + ({x | f x = v.val} : Set X).encard :=
      Set.encard_union_le _ _
    _ ≤ 1 + (k : ℕ∞) := add_le_add (by simp) (hbound v.val)
    _ = (k+1 : ℕ) := by simp [add_comm]

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem availableCard_le_compl (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (v : S) :
    (External f S v.val).ncard ≤ (availableColors (usedMask hS c v)).card := by
  let A := availableColors (usedMask hS c v)
  let U : Set (Fin (k+1)) := {a | coreUses hS c v a}
  have hU : U = (A : Set (Fin (k+1)))ᶜ := by
    ext a
    simp [U, A, availableColors, usedMask]
  have hAC := Set.encard_add_encard_compl (A : Set (Fin (k+1)))
  rw [← hU, Set.encard_coe_eq_coe_finsetCard, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hAC
  have ht := (add_le_add (coreUses_encard hS c v)
    (le_refl (External f S v.val).encard)).trans
    (totalNeighbor_bound hS hbound v)
  change U.encard + (External f S v.val).encard ≤ (k+1 : ℕ) at ht
  rw [← (external_finite hbound (S := S) v.val).cast_ncard_eq, ← hAC, add_comm (A.card : ℕ∞)] at ht
  have hfin : U.encard ≠ ⊤ := (Set.toFinite U).encard_lt_top.ne
  exact_mod_cast (ENat.add_le_add_iff_left hfin).mp ht

noncomputable def entryColor (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (x : Entry f S) : Fin (k+1) :=
  chooseColor (usedMask hS c (entryParent x)) (externalRank f S x.val)

private theorem entryColor_rank_lt (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x : Entry f S) :
    externalRank f S x.val < (availableColors (usedMask hS c (entryParent x))).card :=
  (externalRank_lt hbound x.property.1).trans_le
    (availableCard_le_compl hS hbound c (entryParent x))

theorem entryColor_avoids (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x : Entry f S) :
    ¬ coreUses hS c (entryParent x) (entryColor hS c x) := by
  have h := chooseColor_available (entryColor_rank_lt hS hbound c x)
  simpa [entryColor, usedMask] using h

theorem entryColor_inj (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x y : Entry f S) (he : f x.val = f y.val)
    (h : entryColor hS c x = entryColor hS c y) : x = y := by
  have hep : entryParent x = entryParent y := Subtype.ext he
  have hxr := entryColor_rank_lt hS hbound c x
  have hyr := entryColor_rank_lt hS hbound c y
  unfold entryColor at h
  rw [hep] at h hxr
  apply Subtype.ext
  exact externalRank_injOn hbound (f y.val) ⟨x.property.1, he⟩ ⟨y.property.1, rfl⟩
    (chooseColor_injective hxr hyr h)

theorem entryColor_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    Measurable (entryColor hS c) :=
  (measurable_of_countable (fun p : (Fin (k+1) → Bool) × ℕ => chooseColor p.1 p.2)).comp
    (((usedMask_measurable hS hSm hf hbound c hc).comp (entryParent_measurable hf)).prodMk
      ((externalRank_measurable hf hSm hbound).comp measurable_subtype_coe))

end EdgeBoundary

end BorelGraphMission
end

/- From BorelGraphMission.EdgeOrbit. -/

section
/-! The two ways to color forward orbits of a finitely-to-one map. -/

namespace BorelGraphMission

open Function Set
open scoped Classical

universe u

section LeastWitness

variable {X : Type u} [MeasurableSpace X]

theorem measurable_nat_find (P : ℕ → X → Prop) [∀ x, DecidablePred (fun j => P j x)]
    (hP : ∀ j, MeasurableSet {x | P j x})
    (he : ∀ x, ∃ j, P j x) : Measurable (fun x => Nat.find (he x)) := by
  apply measurable_to_countable'
  intro n
  have hf : {x | Nat.find (he x) = n} =
      {x | P n x} ∩ ⋂ j : ℕ, {x | j < n → ¬P j x} := by
    ext x
    change Nat.find (he x) = n ↔ _
    rw [Nat.find_eq_iff]
    simp
  change MeasurableSet {x | Nat.find (he x) = n}
  rw [hf]
  refine (hP n).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j < n
  · simpa only [hj, true_implies] using (hP j).compl
  · simp [hj]

end LeastWitness

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

def orbitHits (f : X → X) (S : Set X) : Set X := {x | ∃ j, f^[j] x ∈ S}

omit [StandardBorelSpace X] in
theorem orbitHits_measurable (f : X → X) (hf : Measurable f) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (orbitHits f S) := by
  change MeasurableSet {x | ∃ j, f^[j] x ∈ S}
  simpa only [Set.setOf_exists] using MeasurableSet.iUnion (fun j => hf.iterate j hS)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitHits_map_iff (f : X → X) (S : Set X) (hS : MapsTo f S S) (x : X) :
    f x ∈ orbitHits f S ↔ x ∈ orbitHits f S := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using hj⟩
  · rintro ⟨j, hj⟩
    cases j with
    | zero => exact ⟨0, hS hj⟩
    | succ j => exact ⟨j, by simpa only [Function.iterate_succ_apply] using hj⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitHits_of_mem {f : X → X} {S : Set X} {x : X} (hx : x ∈ S) :
    x ∈ orbitHits f S := ⟨0, hx⟩

def stationaryRanks (f : X → X) (b : X → ℕ) : Set X :=
  {x | ∀ j : ℕ, b (f^[j + 1] x) = b (f^[j] x)}

def edgeOrbitCore (f : X → X) (b : X → ℕ) : Set X :=
  periodicPts f ∪ (stationaryRanks f b \ orbitHits f (periodicPts f))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem periodicPts_map (f : X → X) : MapsTo f (periodicPts f) (periodicPts f) :=
  (Function.Commute.refl f).mapsTo_periodicPts

theorem periodicPts_measurable (f : X → X) (hf : Measurable f) :
    MeasurableSet (periodicPts f) := by
  rw [← iUnion_pnat_ptsOfPeriod]
  exact MeasurableSet.iUnion fun j => measurableSet_eq_fun (hf.iterate j) measurable_id

theorem edgeOrbitCore_measurable (f : X → X) (hf : Measurable f) (b : X → ℕ) (hb : Measurable b) :
    MeasurableSet (edgeOrbitCore f b) := by
  have hperiodic := periodicPts_measurable f hf
  have hstationary : MeasurableSet (stationaryRanks f b) := by
    change MeasurableSet {x | ∀ j : ℕ, b (f^[j + 1] x) = b (f^[j] x)}
    simpa only [Set.setOf_forall] using
      MeasurableSet.iInter (fun j => measurableSet_eq_fun (hb.comp (hf.iterate (j+1)))
        (hb.comp (hf.iterate j)))
  exact hperiodic.union (hstationary.diff (orbitHits_measurable f hf hperiodic))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem edgeOrbitCore_map (f : X → X) (b : X → ℕ) : MapsTo f (edgeOrbitCore f b) (edgeOrbitCore f b) := by
  intro x hx
  rcases hx with h | ⟨hb, hnon⟩
  · exact .inl (periodicPts_map f h)
  · refine .inr ⟨?_, fun h => hnon ((orbitHits_map_iff f _ (periodicPts_map f) x).mp h)⟩
    intro j
    simpa only [Function.iterate_succ_apply] using hb (j+1)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem edgeOrbitCore_injOn (f : X → X) (b : X → ℕ)
    (hb : ∀ v : X, InjOn b {x | f x = v}) : InjOn f (edgeOrbitCore f b) := by
  intro x hx y hy hxy
  have hperiodic := periodicPts_map f
  rcases hx with ⟨p, hp, hxp⟩ | ⟨hxs, hxn⟩ <;> rcases hy with ⟨q, hq, hyq⟩ | ⟨hys, hyn⟩
  · exact hxp.eq_of_apply_eq hyq hp hq hxy
  · exact (hyn ⟨1, by simpa only [Function.iterate_one, ← hxy] using hperiodic ⟨p,hp,hxp⟩⟩).elim
  · exact (hxn ⟨1, by simpa only [Function.iterate_one, hxy] using hperiodic ⟨q,hq,hyq⟩⟩).elim
  · have hx0 : b (f x) = b x := hxs 0
    have hy0 : b (f y) = b y := hys 0
    exact hb (f x) rfl hxy.symm (hx0.symm.trans ((congrArg b hxy).trans hy0))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem rankChange_of_noCoreHit (f : X → X) {k : ℕ} (b : X → Fin k) {x : X}
    (hx : x ∉ orbitHits f (edgeOrbitCore f (fun y => (b y).val))) :
    ∃ j : ℕ, b (f^[j] x) ≠ b (f^[j + 1] x) := by
  by_contra! h
  apply hx
  have hn : x ∉ orbitHits f (periodicPts f) := by
    rintro ⟨j, hj⟩
    exact hx ⟨j, .inl hj⟩
  exact orbitHits_of_mem (.inr ⟨fun j => congrArg Fin.val (h j).symm, hn⟩)

section Transition

variable {k : ℕ}

theorem succAbove_succAbove_constant {i j : Fin k} (hij : i ≠ j) (a b : Fin (k+1)) :
    (a.succAbove j).succAbove i = (b.succAbove j).succAbove i := by
  have casesFor (x : Fin (k+1)) : x.succAbove j = j.castSucc ∨ x.succAbove j = j.succ := by
    unfold Fin.succAbove
    split_ifs <;> simp
  rcases lt_or_gt_of_ne hij with hi | hj
  · have h (x : Fin (k+1)) : i.castSucc < x.succAbove j := by
      rcases casesFor x with h | h <;> rw [h]
      · exact Fin.castSucc_lt_castSucc_iff.mpr hi
      · exact Fin.castSucc_lt_iff_succ_le.mpr (Fin.succ_le_succ_iff.mpr hi.le)
    rw [Fin.succAbove_of_castSucc_lt _ _ (h a), Fin.succAbove_of_castSucc_lt _ _ (h b)]
  · have h (x : Fin (k+1)) : x.succAbove j ≤ i.castSucc := by
      rcases casesFor x with h | h <;> rw [h]
      · exact Fin.castSucc_le_castSucc_iff.mpr hj.le
      · change j.val + 1 ≤ i.val
        omega
    rw [Fin.succAbove_of_le_castSucc _ _ (h a), Fin.succAbove_of_le_castSucc _ _ (h b)]

def orbitTransitions (f : X → X) (b : X → Fin k) : ℕ → X → Fin (k+1) → Fin (k+1)
  | 0, _, a => a
  | m+1, x, a => (orbitTransitions f b m (f x) a).succAbove (b x)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitTransitions_add (f : X → X) (b : X → Fin k)
    (m n : ℕ) (x : X) (a : Fin (k+1)) :
    orbitTransitions f b (m + n) x a =
      orbitTransitions f b m x (orbitTransitions f b n (f^[m] x) a) := by
  induction m generalizing x with
  | zero => simp [orbitTransitions]
  | succ m ih =>
    rw [Nat.succ_add, orbitTransitions, orbitTransitions, ih, Function.iterate_succ_apply]

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitTransitions_constant (f : X → X) (b : X → Fin k) {x : X} {j : ℕ}
    (hj : b (f^[j] x) ≠ b (f^[j + 1] x)) (a z : Fin (k+1)) :
    orbitTransitions f b (j + 2) x a = orbitTransitions f b (j + 2) x z := by
  rw [orbitTransitions_add, orbitTransitions_add]
  apply congrArg (orbitTransitions f b j x)
  simpa only [orbitTransitions, Function.iterate_succ_apply'] using
    succAbove_succAbove_constant hj a z

omit [StandardBorelSpace X] in
theorem orbitTransitions_measurable (f : X → X) (hf : Measurable f)
    (b : X → Fin k) (hb : Measurable b) (m : ℕ) (a : Fin (k+1)) :
    Measurable (fun x => orbitTransitions f b m x a) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (measurable_of_countable fun p : Fin (k+1) × Fin k => p.1.succAbove p.2).comp
      ((ih.comp hf).prodMk hb)

omit [MeasurableSpace X] [StandardBorelSpace X] in
noncomputable def firstChangeColor (f : X → X) (b : X → Fin k)
    (x : ((orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ : Set X)) : Fin (k+1) :=
  orbitTransitions f b (Nat.find (rankChange_of_noCoreHit f b x.property) + 2) x.val 0

omit [StandardBorelSpace X] in
theorem firstChangeColor_measurable (f : X → X) (hf : Measurable f) (b : X → Fin k)
    (hb : Measurable b) : Measurable (firstChangeColor f b) := by
  let S : Set X := (orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ
  have hm : Measurable (fun x : S => Nat.find (rankChange_of_noCoreHit f b x.property)) := by
    apply measurable_nat_find
    intro j
    exact (measurableSet_eq_fun
      ((hb.comp (hf.iterate j)).comp measurable_subtype_coe)
      ((hb.comp (hf.iterate (j+1))).comp measurable_subtype_coe)).compl
  have ht : Measurable (fun p : X × ℕ => orbitTransitions f b (p.2+2) p.1 0) :=
    measurable_from_prod_countable_left fun m => orbitTransitions_measurable f hf b hb (m+2) 0
  exact ht.comp (measurable_subtype_coe.prodMk hm)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem firstChangeColor_transition (f : X → X) (b : X → Fin k)
    (x : ((orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ : Set X)) :
    firstChangeColor f b x =
      (firstChangeColor f b
        ⟨f x.val, fun h => x.property ((orbitHits_map_iff f _ (edgeOrbitCore_map f _) x.val).mp h)⟩
      ).succAbove (b x.val) := by
  let XOutside : Set X := (orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ
  let y : XOutside :=
    ⟨f x.val, fun h => x.property ((orbitHits_map_iff f _ (edgeOrbitCore_map f _) x.val).mp h)⟩
  let m := Nat.find (rankChange_of_noCoreHit f b x.property)
  let n := Nat.find (rankChange_of_noCoreHit f b y.property)
  let t := max (m+2) (n+3)
  have hprefix {z : XOutside} (d : ℕ)
      (hd : Nat.find (rankChange_of_noCoreHit f b z.property) + 2 ≤ d) :
      orbitTransitions f b d z.val 0 = firstChangeColor f b z := by
    let j := Nat.find (rankChange_of_noCoreHit f b z.property)
    let r := d - (j+2)
    have he : d = j+2+r := by dsimp [r, j] at *; omega
    rw [he, orbitTransitions_add]
    exact orbitTransitions_constant f b (Nat.find_spec (rankChange_of_noCoreHit f b z.property)) _ _
  have ht : orbitTransitions f b t x.val 0 = firstChangeColor f b x :=
    hprefix t (le_max_left _ _)
  have hty : orbitTransitions f b (t-1) y.val 0 = firstChangeColor f b y :=
    hprefix (t-1) (by have hl : n+3 ≤ t := le_max_right _ _; change n+2 ≤ t-1; omega)
  have he : t = (t-1)+1 := by have hl : n+3 ≤ t := le_max_right _ _; omega
  change firstChangeColor f b x = (firstChangeColor f b y).succAbove (b x.val)
  rw [← ht, ← hty]
  nth_rw 1 [he]
  rfl

end Transition

end BorelGraphMission
end

/- From BorelGraphMission.EdgePropagation. -/

section
/-! Propagate the edge colors outward from the forward-invariant core. -/

namespace BorelGraphMission

open Function Set EdgeBoundary
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {k : ℕ} {f : X → X} {S : Set X}

noncomputable def coreOutgoingColor (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (v : S) : Fin (k+1) :=
  if h : v ≠ coreMap hS v then
    c ⟨(v,coreMap hS v), (singleMapDigraph_adj _ _ _).mpr ⟨h, .inl rfl⟩⟩
  else 0

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem coreOutgoingColor_eq (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v w : S)
    (hvw : f v.val = w.val) (hne : v ≠ w) :
    coreOutgoingColor hS c v =
      c ⟨(v,w), (singleMapDigraph_adj _ _ _).mpr ⟨hne, .inl (Subtype.ext hvw)⟩⟩ := by
  have hw : coreMap hS v = w := Subtype.ext hvw
  subst w
  exact dif_pos hne

theorem coreOutgoingColor_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    Measurable (coreOutgoingColor hS c) := by
  letI : StandardBorelSpace S := hSm.standardBorel
  let D := singleMapDigraph (coreMap hS)
  let T : Set S := {v | v ≠ coreMap hS v}
  let g (v : T) : CoreEdge hS :=
    ⟨(v.val,coreMap hS v.val), (singleMapDigraph_adj _ _ _).mpr ⟨v.property, .inl rfl⟩⟩
  have hm : MeasurableSet T := (measurableSet_eq_fun measurable_id (coreMap_measurable hS hf)).compl
  have hg : Measurable g := by
    change Measurable (fun v : T =>
      (⟨(v.val,coreMap hS v.val), (singleMapDigraph_adj _ _ _).mpr
        ⟨v.property, .inl rfl⟩⟩ : {p : S × S | D.Adj p.1 p.2}))
    exact (measurable_subtype_coe.prodMk
      ((coreMap_measurable hS hf).comp measurable_subtype_coe)).subtype_mk
  exact (hc.comp hg).dite (g := fun _ => 0) measurable_const hm

private noncomputable def colorFrom {T : Set X} (c : T → Fin (k+1)) (x : X) : Fin (k+1) :=
  if h : x ∈ T then c ⟨x,h⟩ else 0

omit [StandardBorelSpace X] in
private theorem colorFrom_measurable {T : Set X} (hT : MeasurableSet T)
    {c : T → Fin (k+1)} (hc : Measurable c) : Measurable (colorFrom c) :=
  hc.dite (g := fun _ => 0) measurable_const hT

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem colorFrom_of_mem {T : Set X} (c : T → Fin (k+1)) (x : T) :
    colorFrom c x.val = c x := dif_pos x.property

omit [MeasurableSpace X] [StandardBorelSpace X] in
noncomputable def coreDepth (f : X → X) (S : Set X) (x : orbitHits f S) : ℕ :=
  Nat.find x.property

omit [StandardBorelSpace X] in
private theorem coreDepth_measurable (hf : Measurable f) (hSm : MeasurableSet S) :
    Measurable (coreDepth f S) :=
  measurable_nat_find (fun j (x : orbitHits f S) => f^[j] x.val ∈ S)
    (fun j => (hf.iterate j |>.comp measurable_subtype_coe) hSm) Subtype.property

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreDepth_is_zero (x : orbitHits f S) : coreDepth f S x = 0 ↔ x.val ∈ S := by
  exact ⟨fun h => by
    have hhit : f^[coreDepth f S x] x.val ∈ S := Nat.find_spec x.property
    rw [h] at hhit
    exact hhit,
    fun hx => Nat.eq_zero_of_le_zero (Nat.find_min' x.property hx)⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreDepth_parent {x y : orbitHits f S} (h : f x.val = y.val)
    (hx : x.val ∉ S) : coreDepth f S x = coreDepth f S y + 1 := by
  unfold coreDepth
  rw [Nat.find_eq_iff]
  constructor
  · rw [Function.iterate_succ_apply, h]
    exact Nat.find_spec y.property
  · intro m hm
    cases m with
    | zero => exact hx
    | succ m =>
      rw [Function.iterate_succ_apply, h]
      exact Nat.find_min y.property (Nat.lt_of_succ_lt_succ hm)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private def depthColor (f : X → X) (b : X → Fin k) (c₀ c₁ : X → Fin (k+1)) :
    ℕ → X → Fin (k+1)
  | 0, x => c₀ x
  | 1, x => c₁ x
  | m+2, x => (depthColor f b c₀ c₁ (m+1) (f x)).succAbove (b x)

omit [StandardBorelSpace X] in
private theorem depthColor_measurable (hf : Measurable f) {b : X → Fin k} (hb : Measurable b)
    {c₀ c₁ : X → Fin (k+1)} (h₀ : Measurable c₀) (h₁ : Measurable c₁) (m : ℕ) :
    Measurable (depthColor f b c₀ c₁ m) := by
  induction m with
  | zero => exact h₀
  | succ m ih =>
    cases m with
    | zero => exact h₁
    | succ m =>
      exact (measurable_of_countable fun p : Fin (k+1) × Fin k => p.1.succAbove p.2).comp
        ((ih.comp hf).prodMk hb)

structure OrbitColors (f : X → X) (b : X → Fin k) (S : Set X)
    (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) where
  color : X → Fin (k+1)
  measurable : Measurable color
  atCore : ∀ x : S, color x.val = coreOutgoingColor hS c x
  atEntry : ∀ x : Entry f S, color x.val = entryColor hS c x
  propagate : ∀ x : X, f x ∉ S → color x = (color (f x)).succAbove (b x)

noncomputable def extendOrbitColors (f : X → X) (hf : Measurable f)
    (b : X → Fin k) (hb : Measurable b) (hbound : FiberBound f k)
    (hS : MapsTo f (edgeOrbitCore f (fun y => (b y).val)) (edgeOrbitCore f (fun y => (b y).val)))
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    OrbitColors f b (edgeOrbitCore f (fun y => (b y).val)) hS c := by
  let S := edgeOrbitCore f (fun y => (b y).val)
  have hSm : MeasurableSet S := edgeOrbitCore_measurable f hf _ ((measurable_of_countable Fin.val).comp hb)
  let T := orbitHits f S
  have hTm : MeasurableSet T := orbitHits_measurable f hf hSm
  let c₀ := colorFrom (coreOutgoingColor hS c)
  let c₁ := colorFrom (entryColor hS c)
  let r (x : T) := depthColor f b c₀ c₁ (coreDepth f S x) x.val
  have hr : Measurable r := by
    have h₀ := colorFrom_measurable hSm (coreOutgoingColor_measurable hS hSm hf c hc)
    have h₁ := colorFrom_measurable (entry_measurable hf hSm)
      (entryColor_measurable hS hSm hf hbound c hc)
    have hm : Measurable (fun p : X × ℕ => depthColor f b c₀ c₁ p.2 p.1) :=
      measurable_from_prod_countable_left fun m => depthColor_measurable hf hb h₀ h₁ m
    exact hm.comp (measurable_subtype_coe.prodMk (coreDepth_measurable hf hSm))
  let g (x : X) := if hx : x ∈ T then r ⟨x,hx⟩ else firstChangeColor f b ⟨x,hx⟩
  have hg : Measurable g := hr.dite (firstChangeColor_measurable f hf b hb) hTm
  refine ⟨g,hg,?_,?_,?_⟩
  · intro x
    have hx : x.val ∈ T := orbitHits_of_mem x.property
    unfold g
    rw [dif_pos hx]
    change depthColor f b c₀ c₁ (coreDepth f S ⟨x.val,hx⟩) x.val = _
    rw [(coreDepth_is_zero ⟨x.val,hx⟩).mpr x.property]
    exact colorFrom_of_mem _ x
  · intro x
    have hx : x.val ∈ T := ⟨1, by simpa only [Function.iterate_one] using x.property.2⟩
    have hy : f x.val ∈ T := orbitHits_of_mem x.property.2
    unfold g
    rw [dif_pos hx]
    change depthColor f b c₀ c₁ (coreDepth f S ⟨x.val,hx⟩) x.val = _
    rw [coreDepth_parent (x := ⟨x.val,hx⟩) (y := ⟨f x.val,hy⟩) rfl x.property.1,
      (coreDepth_is_zero ⟨f x.val,hy⟩).mpr x.property.2]
    exact colorFrom_of_mem _ x
  · intro x hno
    by_cases hx : x ∈ T
    · have hy : f x ∈ T := (orbitHits_map_iff f S hS x).mpr hx
      have hnx : x ∉ S := fun h => hno (hS h)
      have hd : coreDepth f S ⟨f x,hy⟩ ≠ 0 := fun h =>
        hno ((coreDepth_is_zero ⟨f x,hy⟩).mp h)
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hd
      unfold g
      rw [dif_pos hx, dif_pos hy]
      change depthColor f b c₀ c₁ (coreDepth f S ⟨x,hx⟩) x =
        (depthColor f b c₀ c₁ (coreDepth f S ⟨f x,hy⟩) (f x)).succAbove (b x)
      rw [coreDepth_parent (x := ⟨x,hx⟩) (y := ⟨f x,hy⟩) rfl hnx, hm]
      rfl
    · have hy : f x ∉ T := fun h => hx ((orbitHits_map_iff f S hS x).mp h)
      unfold g
      rw [dif_neg hx, dif_neg hy]
      exact firstChangeColor_transition f b ⟨x,hx⟩

end BorelGraphMission
end

/- From BorelGraphMission.EdgeIterates. -/

section
/-! Algebra of the nonnegative multi-iterates used in the forward-free part. -/

namespace BorelGraphMission

open Function

universe u

variable {X : Type u} {n : ℕ}

def naturalBasisVector (i : Fin n) : Fin n → ℕ :=
  fun j => if j = i then 1 else 0

private abbrev iterateList (f : Fin n → X → X) (a : Fin n → ℕ) (s : List (Fin n)) :
    X → X :=
  s.foldr (fun i tail => (f i)^[a i] ∘ tail) id

private theorem commute_iterateList (f : Fin n → X → X) (a : Fin n → ℕ)
    (s : List (Fin n)) (g : X → X) (h : ∀ i, Function.Commute g (f i)) :
    Function.Commute g (iterateList f a s) := by
  induction s with
  | nil => intro x; rfl
  | cons i s ih => exact ((h i).iterate_right (a i)).comp_right ih

private theorem iterateList_add (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (a b : Fin n → ℕ) (s : List (Fin n)) :
    iterateList f (a + b) s = iterateList f a s ∘ iterateList f b s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    funext x
    change (f i)^[a i + b i] (iterateList f (a + b) s x) =
      (f i)^[a i] (iterateList f a s ((f i)^[b i] (iterateList f b s x)))
    rw [Function.iterate_add_apply, ih]
    exact congrArg ((f i)^[a i]) (((commute_iterateList f a s (f i) (h i)).iterate_left (b i))
      (iterateList f b s x))

theorem iterateTuple_add (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (a b : Fin n → ℕ) :
    iterateTuple f (a + b) = iterateTuple f a ∘ iterateTuple f b :=
  iterateList_add f h a b _

private theorem iterateList_eq_id (f : Fin n → X → X) (a : Fin n → ℕ)
    (s : List (Fin n)) (h : ∀ i ∈ s, a i = 0) : iterateList f a s = id := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (f i)^[a i] ∘ iterateList f a s = id
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    rfl

theorem iterateTuple_zero (f : Fin n → X → X) :
    iterateTuple f 0 = id :=
  iterateList_eq_id f 0 _ fun _ _ => rfl

theorem iterateTuple_injective (f : Fin n → X → X) (hf : ∀ i, Injective (f i))
    (a : Fin n → ℕ) : Injective (iterateTuple f a) := by
  unfold iterateTuple
  induction List.finRange n with
  | nil => exact injective_id
  | cons i is ih => exact ((hf i).iterate (a i)).comp ih

theorem iterateTuple_commute (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (a b : Fin n → ℕ) : Function.Commute (iterateTuple f a) (iterateTuple f b) := by
  intro x
  change (iterateTuple f a ∘ iterateTuple f b) x = (iterateTuple f b ∘ iterateTuple f a) x
  rw [← iterateTuple_add f h, ← iterateTuple_add f h, add_comm]

theorem iterateTuple_diagonal (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (t : ℕ) : (iterateTuple f (fun _ => 1))^[t] = iterateTuple f (fun _ => t) := by
  induction t with
  | zero => exact (iterateTuple_zero f).symm
  | succ t ih =>
    rw [Function.iterate_succ', ih, ← iterateTuple_add f h]
    congr 1
    ext i
    change 1 + t = t + 1
    exact Nat.add_comm 1 t

theorem iterateTuple_semiconj {Y : Type*} {p : X → Y} {g : Fin n → Y → Y}
    {f : Fin n → X → X} (h : ∀ i, Function.Semiconj p (f i) (g i)) (a : Fin n → ℕ) :
    Function.Semiconj p (iterateTuple f a) (iterateTuple g a) := by
  unfold iterateTuple
  induction List.finRange n with
  | nil => intro x; rfl
  | cons i is ih =>
    intro x
    exact ((h i).iterate_right (a i) (_ : X)).trans (congrArg ((g i)^[a i]) (ih x))

private theorem iterateList_basis (f : Fin n → X → X) (i : Fin n) (s : List (Fin n))
    (hs : i ∈ s) (hnd : s.Nodup) :
    iterateList f (naturalBasisVector i) s = f i := by
  induction s with
  | nil => simp at hs
  | cons j s ih =>
    have htail := List.nodup_cons.mp hnd
    change (f j)^[(naturalBasisVector i) j] ∘ iterateList f (naturalBasisVector i) s = f i
    by_cases hj : j = i
    · subst j
      have hzero (a : Fin n) (ha : a ∈ s) : naturalBasisVector i a = 0 := by
        have hne : a ≠ i := fun he => htail.1 (he ▸ ha)
        simp [naturalBasisVector, hne]
      rw [iterateList_eq_id f (naturalBasisVector i) s hzero]
      simp [naturalBasisVector]
    · rw [ih (by simpa [Ne.symm hj] using hs) htail.2]
      simp [naturalBasisVector, hj]

theorem iterateTuple_basis (f : Fin n → X → X) (i : Fin n) :
    iterateTuple f (naturalBasisVector i) = f i :=
  iterateList_basis f i _ (List.mem_finRange i) (List.nodup_finRange _)

theorem naturalBasisVector_injective :
    Injective (@naturalBasisVector n) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  simp [naturalBasisVector, hij] at hi

theorem naturalBasisVector_ne_zero (i : Fin n) : naturalBasisVector i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [naturalBasisVector] at hi

theorem add_naturalBasisVector_ne_zero (i j : Fin n) :
    naturalBasisVector i + naturalBasisVector j ≠ 0 := by
  intro h
  have hi := congrFun h i
  change naturalBasisVector i i + naturalBasisVector j i = 0 at hi
  simp [naturalBasisVector] at hi

variable (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))

include h in
theorem forwardFree_map {x : X} (hx : x ∈ forwardFree f) (i : Fin n) :
    f i x ∈ forwardFree f := by
  intro a b hab
  apply add_right_cancel (b := naturalBasisVector i)
  apply hx
  change iterateTuple f (a + naturalBasisVector i) x =
    iterateTuple f (b + naturalBasisVector i) x
  rw [iterateTuple_add f h, iterateTuple_add f h, Function.comp_apply, Function.comp_apply,
    iterateTuple_basis]
  exact hab

include h in
theorem forwardFree_of_map {x : X} (i : Fin n) (hx : f i x ∈ forwardFree f) :
    x ∈ forwardFree f := by
  intro a b hab
  apply hx
  have hcomm (c : Fin n → ℕ) : f i (iterateTuple f c x) = iterateTuple f c (f i x) :=
    commute_iterateList f c _ (f i) (h i) x
  change iterateTuple f a (f i x) = iterateTuple f b (f i x)
  exact (hcomm a).symm.trans ((congrArg (f i) hab).trans (hcomm b))

theorem forwardFree_successors_injective {x : X} (hx : x ∈ forwardFree f) :
    Injective (fun i : Fin n => f i x) := by
  intro i j hij
  apply naturalBasisVector_injective
  apply hx
  simpa [iterateTuple_basis] using hij

theorem forwardFree_not_fixed {x : X} (hx : x ∈ forwardFree f) (i : Fin n) :
    f i x ≠ x := by
  intro hi
  apply naturalBasisVector_ne_zero i
  apply hx
  simpa [iterateTuple_basis, iterateTuple_zero] using hi

include h in
theorem forwardFree_not_twoCycle {x : X} (hx : x ∈ forwardFree f) (i j : Fin n) :
    f j (f i x) ≠ x := by
  intro hi
  apply add_naturalBasisVector_ne_zero j i
  apply hx
  simpa [iterateTuple_add f h, iterateTuple_basis, iterateTuple_zero] using hi

end BorelGraphMission
end

/- From BorelGraphMission.EdgeRegularity. -/

section
/-! Exact degree and the palette lower bound on the forward-free graph. -/

namespace BorelGraphMission

open Function

universe u

variable {X : Type u} {n : ℕ}

def Predecessor (f : Fin n → X → X) (x : X) :=
  Σ i : Fin n, {y : X // f i y = x}

def FreeNeighbor (f : Fin n → X → X) (x : forwardFree f) :=
  {y : forwardFree f // ((mapDigraph f).induce (forwardFree f)).Adj x y}

private def freeSuccessor (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (x : forwardFree f) (i : Fin n) : FreeNeighbor f x :=
  ⟨⟨f i x, forwardFree_map f h x.property i⟩,
    Or.inl ⟨(forwardFree_not_fixed f x.property i).symm, i, rfl⟩⟩

private def freePredecessor (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (x : forwardFree f) (p : Predecessor f x.val) : FreeNeighbor f x := by
  have hp : f p.1 p.2.val ∈ forwardFree f := p.2.property.symm ▸ x.property
  let hp' := forwardFree_of_map f h p.1 hp
  refine ⟨⟨p.2.val, hp'⟩, Or.inr ⟨?_, p.1, p.2.property⟩⟩
  exact fun he => (forwardFree_not_fixed f hp' p.1) (p.2.property.trans he.symm)

private theorem freeNeighborSum_bijective (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (x : forwardFree f) :
    Bijective (Sum.elim (freeSuccessor f h x) (freePredecessor f h x)) := by
  constructor
  · intro e₁ e₂ he
    have hy := congrArg (fun y : FreeNeighbor f x => y.val.val) he
    cases e₁ with
    | inl i =>
      cases e₂ with
      | inl j =>
        exact congrArg Sum.inl (forwardFree_successors_injective f x.property hy)
      | inr p =>
        change f i x.val = p.2.val at hy
        exact (forwardFree_not_twoCycle f h x.property i p.1
          ((congrArg (f p.1) hy).trans p.2.property)).elim
    | inr p =>
      cases e₂ with
      | inl i =>
        change p.2.val = f i x.val at hy
        exact (forwardFree_not_twoCycle f h x.property i p.1
          ((congrArg (f p.1) hy.symm).trans p.2.property)).elim
      | inr q =>
        cases p with
        | mk i y =>
          cases q with
          | mk j z =>
            change y.val = z.val at hy
            have hyfree : y.val ∈ forwardFree f :=
              forwardFree_of_map f h i (y.property.symm ▸ x.property)
            have hij : i = j := forwardFree_successors_injective f hyfree
              (y.property.trans (z.property.symm.trans (congrArg (f j) hy.symm)))
            subst j
            have hyz : y = z := Subtype.ext hy
            subst z
            rfl
  · intro y
    rcases y.property with hxy | hyx
    · rcases hxy.2 with ⟨i, hi⟩
      exact ⟨Sum.inl i, Subtype.ext (Subtype.ext hi)⟩
    · rcases hyx.2 with ⟨i, hi⟩
      exact ⟨Sum.inr ⟨i, y.val.val, hi⟩, Subtype.ext (Subtype.ext rfl)⟩

noncomputable def freeNeighborEquiv (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (x : forwardFree f) :
    (Fin n ⊕ Predecessor f x.val) ≃ FreeNeighbor f x :=
  Equiv.ofBijective _ (freeNeighborSum_bijective f h x)

theorem freeNeighbor_encard_exact {k : ℕ} (f : Fin n → X → X)
    (hcomm : ∀ i j, Function.Commute (f i) (f j)) (hexact : ∀ i, HasExactFibers (f i) k)
    (x : forwardFree f) :
    ({y | ((mapDigraph f).induce (forwardFree f)).Adj x y} : Set (forwardFree f)).encard =
      n * (k + 1) := by
  classical
  let F (i : Fin n) := {y : X // f i y = x.val}
  letI (i : Fin n) : Fintype (F i) :=
    (Set.finite_of_encard_eq_coe (hexact i x.val)).fintype
  have hcard (i : Fin n) : Fintype.card (F i) = k := by
    have he : ENat.card (F i) = k := hexact i x.val
    rw [ENat.card_eq_coe_fintype_card] at he
    exact_mod_cast he
  change ENat.card (FreeNeighbor f x) = _
  rw [← ENat.card_congr (freeNeighborEquiv f hcomm x), ENat.card_sum]
  change ENat.card (Fin n) + ENat.card (Sigma F) = _
  rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Fintype.card_sigma]
  simp [hcard, add_comm, mul_add]

theorem neighbor_encard_le_edge_palette [MeasurableSpace X] {D : Digraph X} {q : ℕ}
    (hc : HasBorelEdgeColoring D q) (x : X) :
    ({y | D.Adj x y} : Set X).encard ≤ q := by
  obtain ⟨c, _, _, hproper⟩ := hc
  let color : {y : X // D.Adj x y} → Fin q := fun y => c ⟨(x, y.val), y.property⟩
  have hinj : Injective color := by
    intro y z he
    apply Subtype.ext
    by_contra hne
    exact hproper x y.val z.val y.property z.property hne he
  simpa using ENat.card_le_card_of_injective hinj

theorem HasBorelEdgeColoring.mono [MeasurableSpace X] {D : Digraph X} {p q : ℕ}
    (hc : HasBorelEdgeColoring D p) (hpq : p ≤ q) :
    HasBorelEdgeColoring D q := by
  obtain ⟨c, hm, hs, hp⟩ := hc
  let e : Fin p → Fin q := Fin.castLE hpq
  have he : Injective e := Fin.castLE_injective _
  exact ⟨e ∘ c, (measurable_of_countable e).comp hm,
    fun f => congrArg e (hs f), fun x y z hxy hxz hne hz =>
      hp x y z hxy hxz hne (he hz)⟩

theorem HasBorelEdgeColoring.induce [MeasurableSpace X] {D : Digraph X} {q : ℕ}
    (hc : HasBorelEdgeColoring D q) (S : Set X) :
    HasBorelEdgeColoring (D.induce S) q := by
  obtain ⟨c, hm, hs, hp⟩ := hc
  let e : OrderedEdge (D.induce S) → OrderedEdge D := fun t =>
    ⟨(t.val.1.val, t.val.2.val), t.property⟩
  have hem : Measurable e := by
    change Measurable (fun t : {p : S × S // (D.induce S).Adj p.1 p.2} =>
      (⟨(t.val.1.val, t.val.2.val), t.property⟩ : {p : X × X // D.Adj p.1 p.2}))
    exact ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd) |>.comp measurable_subtype_coe).subtype_mk
  exact ⟨c ∘ e, hm.comp hem, fun t => hs (e t),
    fun x y z hxy hxz hne => hp x.val y.val z.val hxy hxz (fun h => hne (Subtype.ext h))⟩

end BorelGraphMission
end

/- From BorelGraphMission.EdgeOneMap. -/

section
/-! Borel edge coloring of the graph of one finitely-to-one map. -/

namespace BorelGraphMission

open Function Set EdgeBoundary
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem edgeColoring_of_sourceColor (f : X → X) (hf : Measurable f)
    {q : ℕ} (c : X → Fin q) (hc : Measurable c)
    (hcycle : ∀ x y, f x = y → f y = x → c x = c y)
    (hsiblings : ∀ x y z, f y = x → f z = x →
      y ≠ x → z ≠ x → y ≠ z → c y ≠ c z)
    (hturn : ∀ x y, f y = x → y ≠ x → f x ≠ x → y ≠ f x → c y ≠ c x) :
    HasBorelEdgeColoring (singleMapDigraph f) q := by
  let D := singleMapDigraph f
  let g (e : OrderedEdge D) := if f e.val.1 = e.val.2 then c e.val.1 else c e.val.2
  have hv : Measurable (Subtype.val : OrderedEdge D → X × X) := measurable_subtype_coe
  have hg : Measurable g := Measurable.ite (measurableSet_eq_fun (hf.comp hv.fst) hv.snd)
    (hc.comp hv.fst) (hc.comp hv.snd)
  have hout {x y : X} (hxy : D.Adj x y) (h : f x = y) : g ⟨(x,y),hxy⟩ = c x := if_pos h
  have hin {x y : X} (hxy : D.Adj x y) (h : f y = x) : g ⟨(x,y),hxy⟩ = c y := by
    by_cases h' : f x = y
    · exact (hout hxy h').trans (hcycle x y h' h)
    · exact if_neg h'
  refine ⟨g,hg,?_,?_⟩
  · intro e
    obtain ⟨⟨x,y⟩,he⟩ := e
    rcases ((singleMapDigraph_adj f x y).mp he).2 with h | h
    · exact (hin he.symm h).trans (hout he h).symm
    · exact (hout he.symm h).trans (hin he h).symm
  · intro x y z hxy hxz hneq
    obtain ⟨hyn, hy | hy⟩ := (singleMapDigraph_adj f x y).mp hxy
    · obtain ⟨hzn, hz | hz⟩ := (singleMapDigraph_adj f x z).mp hxz
      · exact (hneq (hy.symm.trans hz)).elim
      · rw [hout hxy hy, hin hxz hz]
        exact (hturn x z hz hzn.symm (hy.trans_ne hyn.symm) (hy.symm ▸ hneq.symm)).symm
    · obtain ⟨hzn, hz | hz⟩ := (singleMapDigraph_adj f x z).mp hxz
      · rw [hin hxy hy, hout hxz hz]
        exact hturn x y hy hyn.symm (hz.trans_ne hzn.symm) (hz.symm ▸ hneq)
      · rw [hin hxy hy, hin hxz hz]
        exact hsiblings x y z hy hz hyn.symm hzn.symm hneq

theorem borel_edge_color_one_of_kst
    (hKST : ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
      (D : Digraph Y), D.IsBorel → (d : ℕ) →
        (∀ x : Y, ({y : Y | D.Adj x y} : Set Y).encard ≤ d) → D.HasColoring (d + 1))
    (f : X → X) (hf : Measurable f) (k : ℕ) (hk : 2 ≤ k) (hbound : FiberBound f k) :
    HasBorelEdgeColoring (singleMapDigraph f) (k + 1) := by
  let b (x : X) : Fin k := ⟨childRank f x, childRank_lt f hbound x⟩
  have hb : Measurable b := by
    apply measurable_to_countable'
    intro a
    have he : b ⁻¹' {a} = (childRank f) ⁻¹' {a.val} := by
      ext x
      change b x = a ↔ childRank f x = a.val
      exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    rw [he]
    exact childRank_measurable f hf hbound (measurableSet_singleton _)
  have hbi (v : X) : InjOn (fun x => (b x).val) {x | f x = v} :=
    childRank_injOn f hbound v
  let S := edgeOrbitCore f (fun x => (b x).val)
  have hS : MapsTo f S S := edgeOrbitCore_map f _
  have hSm : MeasurableSet S := edgeOrbitCore_measurable f hf _
    ((measurable_of_countable Fin.val).comp hb)
  letI : StandardBorelSpace S := hSm.standardBorel
  let d := coreMap hS
  have hdi : Injective d := fun x y he =>
    Subtype.ext (edgeOrbitCore_injOn f _ hbi x.property y.property (congrArg Subtype.val he))
  have hdm := coreMap_measurable hS hf
  have hcolor : HasBorelEdgeColoring (singleMapDigraph d) (k+1) :=
    (edge_coloring_three_of_degreeTwo hKST (singleMapDigraph d)
    (singleMapDigraph_borel d hdm) (singleMapDigraph_degree_le_two d hdi)).mono (by omega)
  obtain ⟨c,hcm,hcs,hcp⟩ := hcolor
  let A := extendOrbitColors f hf b hb hbound hS c hcm
  let C := A.color
  have hout {v w : S} (h : f v.val = w.val) (hne : v ≠ w) :
      C v.val = c ⟨(v,w), (singleMapDigraph_adj d _ _).mpr ⟨hne,.inl (Subtype.ext h)⟩⟩ :=
    (A.atCore v).trans (coreOutgoingColor_eq hS c v w h hne)
  have hin {v w : S} (h : f w.val = v.val) (hne : v ≠ w) :
      C w.val = c ⟨(v,w), (singleMapDigraph_adj d _ _).mpr ⟨hne,.inr (Subtype.ext h)⟩⟩ := by
    exact (hout h hne.symm).trans (hcs _).symm
  have hentry {x : X} (hx : x ∉ S) (hx' : f x ∈ S) :
      C x = entryColor hS c ⟨x,hx,hx'⟩ := A.atEntry ⟨x,hx,hx'⟩
  have havoids {x : X} (hx : x ∉ S) {v : S} (h : f x = v.val) :
      ¬ coreUses hS c v (C x) := by
    let e : Entry f S := ⟨x, hx, h.symm ▸ v.property⟩
    have hv : entryParent e = v := Subtype.ext h
    change ¬ coreUses hS c v (A.color e.val)
    rw [A.atEntry e, ← hv]
    exact entryColor_avoids hS hbound c e
  refine edgeColoring_of_sourceColor f hf C A.measurable ?_ ?_ ?_
  · intro x y hxy hyx
    by_cases hne : x = y
    · rw [hne]
    · have hx : x ∈ S := by
        apply Or.inl
        refine ⟨2, by decide, ?_⟩
        change f^[2] x = x
        rw [Function.iterate_succ_apply', Function.iterate_one, hxy, hyx]
      let v : S := ⟨x,hx⟩
      let w : S := ⟨y,hxy ▸ hS hx⟩
      have hvw : v ≠ w := fun h => hne (congrArg Subtype.val h)
      exact (hout hxy hvw).trans (hin hyx hvw).symm
  · intro x y z hy hz hyn hzn hyz
    by_cases hx : x ∈ S
    · let v : S := ⟨x,hx⟩
      by_cases hys : y ∈ S <;> by_cases hzs : z ∈ S
      · exact (hyz (edgeOrbitCore_injOn f _ hbi hys hzs (hy.trans hz.symm))).elim
      · let w : S := ⟨y,hys⟩
        have hvw : v ≠ w := fun h => hyn (congrArg Subtype.val h.symm)
        intro he
        exact havoids hzs (v := v) hz ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inr (Subtype.ext hy)⟩, (hin hy hvw).symm.trans he⟩
      · let w : S := ⟨z,hzs⟩
        have hvw : v ≠ w := fun h => hzn (congrArg Subtype.val h.symm)
        intro he
        exact havoids hys (v := v) hy ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inr (Subtype.ext hz)⟩, (hin hz hvw).symm.trans he.symm⟩
      · intro he
        rw [hentry hys (hy.symm ▸ hx), hentry hzs (hz.symm ▸ hx)] at he
        exact hyz (congrArg Subtype.val (entryColor_inj hS hbound c _ _ (hy.trans hz.symm) he))
    · change A.color y ≠ A.color z
      rw [A.propagate y (hy.symm ▸ hx), A.propagate z (hz.symm ▸ hx), hy, hz]
      intro he
      exact hyz (hbi x hy hz (congrArg Fin.val (Fin.succAbove_right_injective he)))
  · intro x y hy hyn hfx hyfx
    by_cases hx : x ∈ S
    · let v : S := ⟨x,hx⟩
      let w : S := ⟨f x,hS hx⟩
      have hvw : v ≠ w := fun h => hfx (congrArg Subtype.val h.symm)
      by_cases hys : y ∈ S
      · let z : S := ⟨y,hys⟩
        have hvz : v ≠ z := fun h => hyn (congrArg Subtype.val h.symm)
        have hzw : z ≠ w := fun h => hyfx (congrArg Subtype.val h)
        rw [hin hy hvz, hout rfl hvw]
        exact hcp v z w _ _ hzw
      · intro he
        exact havoids hys (v := v) hy ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inl rfl⟩, (hout rfl hvw).symm.trans he.symm⟩
    · change A.color y ≠ A.color x
      rw [A.propagate y (hy.symm ▸ hx), hy]
      exact Fin.succAbove_ne _ _

end BorelGraphMission
end

/- From BorelGraphMission.DegreeColoring. -/

section
set_option autoImplicit false

namespace BorelGraphMission

open Set Function

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem measurableAdj (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet {z : X × X | D.Adj z.1 z.2} :=
  hD.union (measurable_swap hD)

private theorem independentPartition (D : Digraph X) (hD : D.IsBorel)
    (hFinite : ∀ x : X, {y | D.Adj x y}.Finite) :
    ∃ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) ∧
      (∀ i, D.IsIndependent (A i)) ∧
      (∀ x : X, ∃ i, x ∈ A i) ∧ Pairwise (Disjoint on A) := by
  classical
  obtain ⟨U, hUm, hSep⟩ :=
    exists_seq_separating X MeasurableSet.univ (univ : Set X)
  let signature (n : ℕ) (x : X) (i : Fin n) : Bool := decide (x ∈ U i)
  have hSig (n : ℕ) (s : Fin n → Bool) :
      MeasurableSet {x | signature n x = s} := by
    have hset : {x | signature n x = s} =
        ⋂ i : Fin n, {x | signature n x i = s i} := by
      ext x
      simp [funext_iff]
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    cases hs : s i
    · convert (hUm i).compl using 1
      ext x
      by_cases hx : x ∈ U i <;> simp [signature, hs, hx]
    · simpa [signature, hs] using hUm i
  let classes (a : Σ n : ℕ, Fin n → Bool) : Set X :=
    {x | signature a.1 x = a.2 ∧ ∀ y, D.Adj x y → signature a.1 y ≠ a.2}
  have hClass (a : Σ n : ℕ, Fin n → Bool) : MeasurableSet (classes a) := by
    have hProjection := measurableSet_exists_rel
      (fun x y => D.Adj x y ∧ signature a.1 y = a.2)
      ((measurableAdj D hD).inter (measurable_snd (hSig a.1 a.2)))
      (fun x => (hFinite x).countable.mono fun _ hy => hy.1)
    convert (hSig a.1 a.2).inter hProjection.compl using 1
    ext x
    simp [classes]
  have hCover (x : X) : ∃ a, x ∈ classes a := by
    have hDiff (y : {y | D.Adj x y}) :
        ∃ i : ℕ, (x ∈ U i) ≠ (y.val ∈ U i) := by
      by_contra! hn
      have hxy := hSep x (mem_univ _) y.val (mem_univ _) fun i => iff_of_eq (hn i)
      rcases y.property with h | h
      · exact D.loopless x (by simpa only [hxy] using h)
      · exact D.loopless x (by simpa only [hxy] using h)
    letI := (hFinite x).fintype
    choose index hIndex using hDiff
    let n : ℕ := Finset.univ.sup index + 1
    refine ⟨⟨n, signature n x⟩, rfl, ?_⟩
    intro y hy heq
    let z : {y | D.Adj x y} := ⟨y, hy⟩
    have hi : index z < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ z))
    have hs := congrFun heq ⟨index z, hi⟩
    exact hIndex z (propext (by simpa [signature, z, decide_eq_decide, iff_comm] using hs))
  have hInd (a : Σ n : ℕ, Fin n → Bool) : D.IsIndependent (classes a) := by
    intro x y hx hy hxy
    exact hx.2 y (Or.inl hxy) hy.1
  obtain ⟨codes, hCodes⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → Bool)
  let C : ℕ → Set X := fun i => classes (codes i)
  let A : ℕ → Set X := disjointed C
  refine ⟨A, ?_, ?_, ?_, disjoint_disjointed C⟩
  · intro i
    rw [show A i = C i ∩ ⋂ j < i, (C j)ᶜ from disjointed_eq_inter_compl C i]
    exact (hClass _).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hClass _).compl)
  · intro i x y hx hy
    exact hInd _ (disjointed_subset C i hx) (disjointed_subset C i hy)
  · intro x
    obtain ⟨a, ha⟩ := hCover x
    obtain ⟨j, rfl⟩ := hCodes a
    have hx : x ∈ ⋃ i, C i := mem_iUnion.mpr ⟨j, ha⟩
    rw [← iUnion_disjointed] at hx
    exact mem_iUnion.mp hx

private noncomputable def chooseColor {d : ℕ} (P : Fin (d + 1) → Prop)
    (hP : ∃ a, P a) : Fin (d + 1) := by
  classical
  exact (Finset.univ.filter P).min'
    (let ⟨a, ha⟩ := hP
     ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)

private theorem chooseColor_spec {d : ℕ} (P : Fin (d + 1) → Prop)
    (hP : ∃ a, P a) (a : Fin (d + 1)) :
    chooseColor P hP = a ↔ P a ∧ ∀ b < a, ¬ P b := by
  classical
  unfold chooseColor
  have hm := Finset.min'_mem (Finset.univ.filter P)
    (let ⟨a, ha⟩ := hP
     ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
  constructor
  · intro he
    rw [he] at hm
    refine ⟨(Finset.mem_filter.mp hm).2, fun b hb hPb => ?_⟩
    have hle := Finset.min'_le (Finset.univ.filter P) b (Finset.mem_filter.mpr ⟨by simp, hPb⟩)
    rw [he] at hle
    exact (not_lt_of_ge hle) hb
  · rintro ⟨ha, hLower⟩
    apply le_antisymm (Finset.min'_le _ a (Finset.mem_filter.mpr ⟨by simp, ha⟩))
    exact le_of_not_gt fun h => hLower _ h (Finset.mem_filter.mp hm).2

variable {d : ℕ}

private theorem greedyStep (D : Digraph X) (hD : D.IsBorel)
    (hDegree : ∀ x : X, {y | D.Adj x y}.encard ≤ d) (S : Set X)
    (hS : MeasurableSet S) (f : X → Fin (d + 1))
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    ∃ g : X → Fin (d + 1), (∀ a, MeasurableSet (g ⁻¹' {a})) ∧
      ∀ x y, y ∈ S → D.Adj x y → g x ≠ f y := by
  classical
  let P (x : X) (a : Fin (d + 1)) := ¬ ∃ y ∈ S, D.Adj x y ∧ f y = a
  have hFinite (x : X) := Set.finite_of_encard_le_coe (hDegree x)
  have hAvailable (x : X) : ∃ a, P x a := by
    let neighbors := (hFinite x).toFinset
    have hcard : neighbors.card ≤ d := by
      have hx := hDegree x
      rw [(hFinite x).encard_eq_coe_toFinset_card] at hx
      exact_mod_cast hx
    have hlt : (neighbors.image f).card < (Finset.univ : Finset (Fin (d + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans hcard)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨a, ?_⟩
    rintro ⟨y, _, hy, rfl⟩
    exact ha (Finset.mem_image.mpr ⟨y, (hFinite x).mem_toFinset.mpr hy, rfl⟩)
  let g (x : X) := chooseColor (P x) (hAvailable x)
  have hP (a : Fin (d + 1)) : MeasurableSet {x | P x a} := by
    have hm := measurableSet_exists_rel (fun x y => y ∈ S ∧ D.Adj x y ∧ f y = a)
      ((measurable_snd hS).inter ((measurableAdj D hD).inter (measurable_snd (hf a))))
      (fun x => (hFinite x).countable.mono fun _ hy => hy.2.1)
    exact hm.compl
  refine ⟨g, ?_, ?_⟩
  · intro a
    convert (hP a).inter (MeasurableSet.iInter fun b : Fin (d + 1) =>
      MeasurableSet.iInter fun _ : b < a => (hP b).compl) using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
    exact chooseColor_spec (P x) (hAvailable x) a
  · intro x y hy hAdj heq
    have hUse := ((chooseColor_spec (P x) (hAvailable x) (g x)).mp rfl).1
    exact hUse ⟨y, hy, hAdj, heq.symm⟩

/-- A Borel graph of degree bounded by d admits a Borel (d+1)-coloring. -/
theorem kst_borelColoring_of_degreeBound {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (d : ℕ)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ d) :
    D.HasColoring (d + 1) := by
  classical
  obtain ⟨A, hAm, hAi, hCover, hDisj⟩ :=
    independentPartition D hBorel (fun x => Set.finite_of_encard_le_coe (hDegree x))
  let prev (i : ℕ) : Set X := ⋃ j : ℕ, ⋃ (_ : j < i), A j
  have hPrev (i : ℕ) : MeasurableSet (prev i) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hAm j
  let C := {f : X → Fin (d + 1) // ∀ a, MeasurableSet (f ⁻¹' {a})}
  let chooseStep (i : ℕ) (f : C) :=
    greedyStep D hBorel hDegree (prev i) (hPrev i) f.val f.property
  let update (i : ℕ) (f : C) : C := by
    let g := (chooseStep i f).choose
    refine ⟨(A i).piecewise g f.val, fun a => ?_⟩
    have he : (A i).piecewise g f.val ⁻¹' {a} =
        (A i ∩ g ⁻¹' {a}) ∪ ((A i)ᶜ ∩ f.val ⁻¹' {a}) := by
      ext x
      by_cases hx : x ∈ A i <;> simp [Set.piecewise, hx]
    rw [he]
    exact ((hAm i).inter ((chooseStep i f).choose_spec.1 a)).union
      ((hAm i).compl.inter (f.property a))
  let stages : ℕ → C := Nat.rec ⟨fun _ => 0, fun _ => measurable_const (MeasurableSet.singleton _)⟩
    update
  have hFixed (x : X) (i : ℕ) (hi : x ∈ A i) (j : ℕ) (hj : i + 1 ≤ j) :
      (stages j).val x = (stages (i + 1)).val x := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : i = j
      · subst j
        rfl
      · have hx : x ∉ A j := fun hx => (Set.disjoint_left.mp (hDisj heq)) hi hx
        change (A j).piecewise (chooseStep j (stages j)).choose (stages j).val x = _
        rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        exact ih (by omega)
  let index (x : X) := (hCover x).choose
  have hIndex (x : X) : x ∈ A (index x) := (hCover x).choose_spec
  have hIndexEq (x : X) (i : ℕ) : x ∈ A i ↔ index x = i := by
    constructor
    · intro hi
      by_contra hn
      exact Set.disjoint_left.mp (hDisj hn) (hIndex x) hi
    · intro hi
      exact hi ▸ hIndex x
  let f (x : X) := (stages (index x + 1)).val x
  have hValue (x : X) (i : ℕ) (hi : x ∈ A i) :
      f x = (stages (i + 1)).val x := by
    simp only [f, (hIndexEq x i).mp hi]
  refine ⟨f, ?_, ?_⟩
  · intro a
    have he : f ⁻¹' {a} = ⋃ i, A i ∩ (stages (i + 1)).val ⁻¹' {a} := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨index x, hIndex x, hx⟩
      · intro hx
        obtain ⟨i, hi, ha⟩ := mem_iUnion.mp hx
        change f x = a
        rw [hValue x i hi]
        exact ha
    rw [he]
    exact MeasurableSet.iUnion fun i => (hAm i).inter ((stages (i + 1)).property a)
  · have hLater (x y : X) (hAdj : D.Adj x y) (hlt : index y < index x) : f x ≠ f y := by
      have hy : y ∈ prev (index x) := mem_iUnion.mpr ⟨index y, mem_iUnion.mpr ⟨hlt, hIndex y⟩⟩
      have h := (chooseStep (index x) (stages (index x))).choose_spec.2 x y hy hAdj
      have hx : f x = (chooseStep (index x) (stages (index x))).choose x := by
        change (A (index x)).piecewise _ _ x = _
        exact Set.piecewise_eq_of_mem _ _ _ (hIndex x)
      rw [hx]
      exact h.trans_eq (hFixed y (index y) (hIndex y) (index x) hlt)
    intro x y hxy
    rcases lt_trichotomy (index x) (index y) with hl | he | hg
    · exact Ne.symm (hLater y x (Or.inr hxy) hl)
    · exact (hAi (index x) (hIndex x) (he.symm ▸ hIndex y) hxy).elim
    · exact hLater x y (Or.inl hxy) hg

end BorelGraphMission
end

/- From BorelGraphMission.EdgeColoring. -/

section
namespace BorelGraphMission

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

/-- Kernel.tex, Theorem 6.2. A single map with fibers of size at most (k ≥ 2)
has a Borel proper edge coloring with (k+1) colors. -/
theorem borel_edge_color_one (f : X → X) (hf : Measurable f) (k : ℕ)
    (hk : 2 ≤ k) (hbound : FiberBound f k) :
    HasBorelEdgeColoring (mapDigraph (fun _ : Fin 1 => f)) (k + 1) :=
  borel_edge_color_one_of_kst kst_borelColoring_of_degreeBound f hf k hk hbound

/-- Kernel.tex, Corollary 6.3. The fiber bound can vary with the map. -/
theorem borel_edge_color_sum {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) (hbound : ∀ i, FiberBound (f i) (k i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, (k i + 1)) :=
  edge_coloring_of_single_colorings f hf (fun i => k i + 1)
    (fun i => borel_edge_color_one (f i) (hf i) (k i) (hk i) (hbound i))

end BorelGraphMission
end

open BorelGraphMission

universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

theorem solution {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) (hbound : ∀ i, FiberBound (f i) (k i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, (k i + 1)) :=
  BorelGraphMission.borel_edge_color_sum f hf k hk hbound

#print axioms solution
