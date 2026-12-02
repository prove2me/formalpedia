-- Prove2me | Theorems.hex_f8.hex_98.Thm_FixedMachinePrec_descendants_after_same_frame_injection
-- name    : FixedMachinePrec.descendants_after_same_frame_injection
-- status  : Open
-- author  : @kj
-- created : 2026-12-02T09:26:34.618881+00:00
-- url     : https://prove2.me/theorems/f8989563-d42c-494a-b4b9-8cf9344d5455
-- title:
--   Descendants after an inherited carry and a new injection
-- statement:
--   For a large gap certified by a common flat cutoff in the first promotion pass, the exact local schedule, its endpoint cone inclusions, and the parent-wide cutoff complement represented by the flat carry union the new injection are supplied. This global union is upward closed in the working frame. Construct the bounded descendant family of the gap, with node and mark certificates for its nonterminal members.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7.3, retained separator positions and center; §7.5, construction of the annotated hierarchy.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem descendants_after_same_frame_injection {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank) (seed : Finset (Fin N)) (finalSlot : Finset (Fin N)) (exterior : List (Finset (Fin N))) (history : Finset (Fin N))
    (kind : history=Finset.univ ∨ ∃ Z ∈ exterior, history=predCone prec Z)
    (formula : seed = predCone prec finalSlot ∪ (history \ weakSuccCone prec finalSlot)) (normalized : List (Finset (Fin N))) (center : ℕ)
    (original : IsFullSchedule prec m seed normalized) (complete : IsFullSchedule prec m Finset.univ (normalized ++ finalSlot :: exterior)) :
    let I := seed ∩ predCone prec finalSlot
    let flip := fun x y => prec y x
    Separates prec normalized I center → Separates flip normalized.reverse (seed \ I) (normalized.length+1-center) →
    let F := family prec rank m
    let layer := fun k => F k ∪ family (fun x y => prec y x) (fun x => N+1-rank x) m k
    let charged := fun (g : ℕ) => g ≤ 1 ∨ ∃ (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (G : Fin g → Finset (Fin N)),
      Z.card = m ∧ Z ⊆ W ∧ V ⊆ W ∧ (∀ i, ∃ x ∈ V, x ∈ G i ∧ x ∉ L) ∧
      (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) ∧ (∀ i x, x ∈ G i → ∀ y, p x y → y ∈ G i) ∧
      (∀ i j, i ≠ j → Disjoint (G i ∩ W) (G j ∩ W)) ∧ (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e)
    let grouped := fun h c (X : Finset (Fin N)) => ∃ head ∈ layer h, ∃ tail : List (Finset (Fin N)),
      charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ layer c) ∧ X = tail.foldl (· ∪ ·) head
    let atom := layer 1
    let node := fun V : Finset (Fin N) => ∃ (τ : Fin N → ℕ) (a p q b : ℕ) (L : Finset (Fin N)),
          a ≤ p ∧ p < q ∧ q ≤ b ∧ (∀ x, x ∈ V ↔ p < τ x ∧ τ x < q) ∧
          ∃ Q, grouped (m+4) 2 Q ∧ ∃ P ∈ atom, ∃ B ∈ atom,
            (∀ x ∈ V, x ∈ Q ↔ x ∉ L) ∧ (∀ x ∈ V \ L, x ∈ P) ∧ (∀ x ∈ P, τ x < q) ∧
            (∀ x ∈ B, τ x ≤ p) ∧ (∀ x ∈ Q, τ x ≤ p → x ∈ B) ∧
          ∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom,
            (∀ x ∈ V ∩ L, x ∈ X ∩ Y) ∧ (∀ x ∈ X, p < τ x) ∧ (∀ x ∈ Y, τ x < b) ∧
            (∀ x ∈ Z, q ≤ τ x) ∧
            ((∃ H, grouped 2 1 H ∧ (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∈ Y ∧ x ∉ H)) ∧
              (∀ x ∈ L, q ≤ τ x → x ∈ Z)) ∨
             ∃ A ∈ atom, ∃ R ∈ atom, ∃ C ∈ atom, ∃ v, q ≤ v ∧
              (∀ x, a < τ x → τ x < b → (x ∈ L ↔ x ∉ A ∧ x ∈ R)) ∧
              (∀ x ∈ C, v ≤ τ x) ∧ (∀ x ∈ L, v ≤ τ x → x ∈ C) ∧
              (∀ x ∈ L, q ≤ τ x → τ x < v → x ∈ Z))
    let cut := fun (W : Finset (Fin N)) (S : List (Finset (Fin N))) (t : ℕ) => ∃ (τ : Fin N → ℕ) (q : ℕ),
          ((∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ τ x < q) ∨
           (∀ x, x ∈ slotsBetween S 0 t ↔ x ∈ W ∧ q < τ x)) ∧
          ∃ P ∈ atom, ∃ Dq ∈ atom, ∃ wP ∈ atom, ∃ wD ∈ atom,
          (∀ x ∈ W, x ∈ P → τ x < q) ∧ (∀ x ∈ W, x ∈ Dq → q < τ x) ∧
          (∀ x ∈ W, x ∈ wP ↔ x ∈ P ∨ τ x = q) ∧ (∀ x ∈ W, x ∈ wD ↔ x ∈ Dq ∨ τ x = q) ∧
          ((∃ H, (∃ P ∈ atom, ∃ carry, grouped 2 1 carry ∧ H = P \ carry) ∧ (∀ x ∈ W, τ x < q → x ∉ H → x ∈ P) ∧
                   (∀ x ∈ W, q < τ x → x ∈ H → x ∈ Dq)) ∨
           ∃ H₀ ∈ atom, ∃ R ∈ atom, ∃ wV ∈ atom, ∃ v, q < v ∧
             (∀ x ∈ W, x ∈ wV → v ≤ τ x) ∧ (∀ x ∈ W, v ≤ τ x → x ∈ H₀ → x ∈ wV) ∧
             (∀ x ∈ W, τ x < q → x ∉ H₀ ∩ R → x ∈ P) ∧
             (∀ x ∈ W, q < τ x → τ x < v → x ∈ H₀ ∩ R → x ∈ Dq))
    let E := unionSlots (normalized.drop center)
    let K := E ∩ (seed \ I)
    let rr := fun x => N+1-rank x
    ∀ (U : List (Finset (Fin N))) (marks : List ℕ) (last : ℕ),
      (∃ A B, A.toFinset=K ∧ B.toFinset=E \ K ∧ A.Pairwise (fun x y => rr x < rr y) ∧ B.Pairwise (fun x y => rr x < rr y) ∧ IsPriorityList flip E (A++B) ∧ IsNormalized flip m E (A++B) U) → IsFullSchedule flip m E U → U.length = (normalized.drop center).length →
      IsFullSchedule prec m seed (normalized.take center ++ U.reverse) →
      slotsBetween (normalized.take center ++ U.reverse) 0 center = slotsBetween normalized 0 center →
      let sep' := fun L t => if t=0 then L=∅ else Separates flip U L t
      (0::marks).Pairwise (· < ·) → (0::marks).getLast? = some last → sep' K last →
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ U.length ∧ ∃ k ≤ N, Separates flip U (K.filter fun x => rr x ≤ k) t) →
      (0::marks).IsChain (fun a b => ∃ k ≤ N, let L := K.filter fun x => rr x ≤ k
        sep' L a ∧ sep' L b ∧ ∃ e ∈ U.getD (b-1) ∅, ∀ y ∈ E \ L, ¬flip y e) →
      let S := normalized.take center ++ U.reverse
      let actual := center :: (marks.reverse.map (fun q => normalized.length+1-q))
      ∀ A ∈ gaps S actual, A ≠ slotsBetween normalized 0 center → m < A.card →
      ∀ p q k : ℕ, p < q → q ≤ U.length+1 → k ≤ N →
      (q=U.length+1 → k=N) →
      let L := K.filter (fun x => rr x ≤ k)
      sep' L p → (q < U.length+1 → Separates flip U L q) →
      (q < U.length+1 → ∃ e ∈ U.getD (q-1) ∅, ∀ y ∈ E \ L, ¬flip y e) →
      A = slotsBetween U p q → IsFullSchedule flip m A ((U.drop p).take (q-1-p)) →
      let G := history \ weakPredCone flip finalSlot
      let firstEntry := G ∩ Atom.rankSuffixSet rr (k+1)
      let companion := succCone flip finalSlot
      (A ∩ (firstEntry ∪ companion) = A \ L) →
      (∀ x ∈ firstEntry ∪ companion, x ∈ seed) →
      (p ≠ 0 → ∀ x ∈ firstEntry ∪ companion, x ∈ E → localTime U x ≤ p → x ∈ weakPredCone flip (U.getD (p-1) ∅)) →
      let row := fun t => U.getD (t-1) ∅
      let leftSlot := if p=0 then finalSlot else row p
      let rightSlot := if q=U.length+1 then normalized.getD (center-1) ∅ else row q
      let rightCone := predCone flip rightSlot
      let leftCone := succCone flip leftSlot
      let Q := firstEntry ∪ companion
      (A ∩ Q ⊆ rightCone) → (A \ Q ⊆ leftCone) → (A \ companion ⊆ G) →
      ∀ (a b d t : List (Fin N)) (V : List (Finset (Fin N))) (kept : List ℕ) (v : ℕ),
        let pri := a++b++d++t
        IsPriorityList flip A pri → IsNormalized flip m A pri V →
        (∀ l ∈ [a,b,d,t], l.Pairwise (fun x y => rr x < rr y)) →
        a.toFinset=(A∩rightCone) \ Q → b.toFinset=(A∩Q) \ companion → d.toFinset=A∩companion → t.toFinset=A \ rightCone →
        (0::kept).Pairwise (· < ·) → (0::kept).getLast?=some v → v∈kept → Separates flip V (A∩rightCone) v →
        let flat := fun F => ∃ h, 1 ≤ h ∧ h ≤ N+1 ∧ (F=companion ∪ Atom.rankSuffixSet rr h ∨ F=companion ∩ Atom.rankSuffixSet rr h)
        let separates := fun F j => if j=0 then (A ∩ (rightCone \ F)) ⊆ leftCone else Separates flip V (A∩(rightCone \ F)) j
        (∀ j∈kept, 1 ≤ j ∧ j ≤ V.length ∧ ∃ F, flat F ∧ Separates flip V (A∩(rightCone \ F)) j) →
        (0::kept).IsChain (fun a b => ∃ F, flat F ∧ separates F a ∧ separates F b ∧
          ((∃ e ∈ V.getD (b-1) ∅, ∀ y ∈ A \ (A ∩ (rightCone \ F)), ¬flip y e) ∨ (a=0 ∧ b=v ∧ A∩(rightCone \ F)=A∩rightCone))) →
        let E₂ := unionSlots (V.drop v)
        let K₂ := E₂ \ rightCone
        ∀ (U₂ : List (Finset (Fin N))) (more : List ℕ) (last₂ : ℕ), IsFullSchedule prec m E₂ U₂ → U₂.length=V.length-v →
        (∃ X Y, X.toFinset=K₂ ∧ Y.toFinset=E₂ \ K₂ ∧ X.Pairwise (fun x y => rank x < rank y) ∧ Y.Pairwise (fun x y => rank x < rank y) ∧ IsPriorityList prec E₂ (X++Y) ∧ IsNormalized prec m E₂ (X++Y) U₂) →
        (0::more).Pairwise (· < ·) → (0::more).getLast?=some last₂ →
        let sep₂ := fun L z => if z=0 then L=∅ else Separates prec U₂ L z
        sep₂ K₂ last₂ → (0::more).IsChain (fun a b => ∃ k ≤ N, let L := K₂.filter fun x => rank x ≤ k
          sep₂ L a ∧ sep₂ L b ∧ ∃ e ∈ U₂.getD (b-1) ∅, ∀ y ∈ E₂ \ L, ¬prec y e) →
        (∀ j∈more, 1 ≤ j ∧ j ≤ U₂.length ∧ ∃ k ≤ N, Separates prec U₂ (K₂.filter fun x => rank x ≤ k) j) →
        let s := U₂ ++ (V.take v).reverse
        let ts := more ++ kept.reverse.map (fun z => V.length+1-z)
        IsFullSchedule prec m A s → ts≠[] → ts.Pairwise (· < ·) → (∀ j∈ts, 1 ≤ j ∧ j ≤ s.length) →
        (∀ z∈kept, V.length+1-z∈ts ∧ slotsBetween s 0 (V.length+1-z) = slotsBetween V.reverse 0 (V.length+1-z)) →
        (∀ j∈more, cut A s j) →
        ∀ a₁ b₁ : ℕ, a₁ < b₁ → b₁ ≤ v → ∀ F, flat F → separates F a₁ → separates F b₁ →
        ((∃ e ∈ V.getD (b₁-1) ∅, ∀ y ∈ A \ (A ∩ (rightCone \ F)), ¬flip y e) ∨ (a₁=0 ∧ b₁=v ∧ A∩(rightCone \ F)=A∩rightCone)) →
        let X := slotsBetween V a₁ b₁
        let low₁ := A ∩ (rightCone \ F)
        let boundary := if a₁=0 then leftSlot else V.getD (a₁-1) ∅
        let injection := leftCone \ rightCone
        m < X.card → IsFullSchedule flip m X ((V.drop a₁).take (b₁-1-a₁)) →
        (X ∩ low₁ ⊆ succCone flip boundary ∩ rightCone) →
        (X \ low₁ ⊆ predCone flip (V.getD (b₁-1) ∅)) →
        (A ∩ (F ∪ injection) = A \ low₁) → (∀ x∈F ∪ injection, ∀ y, flip x y → y∈F ∪ injection) →
        ∃ D : Finset (Finset (Fin N)), X∈D ∧(∀ Y∈D,node Y) ∧ ∀ W ∈ D, m<W.card → ∃ T ts, IsFullSchedule prec m W T ∧ ts ≠ [] ∧
            ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 1 ≤ t ∧ t ≤ T.length) ∧ (∀ t ∈ ts, cut W T t) ∧
            ∀ G ∈ gaps T ts, G.Nonempty → (G ∈ D ∧ m<G.card ∧ G.card<W.card) ∨ (G.card=m ∧ IsAntichainSet prec G)   := by sorry

end FixedMachinePrec
