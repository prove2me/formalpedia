-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_properDisplacementColoring_extension
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:06:56.116751+00:00
-- url     : https://prove2.me/submissions/581e6aa4-304a-442c-ad77-5437974c3d31

import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility

/-!
# Strong irreducibility under finite-window maps

Two desired output patterns lift to input patterns on the corresponding
supports expanded by the window. Enlarging the forbidden displacement set
ensures that these expanded supports can still be amalgamated.

The proper-coloring example extends partial colorings by greedy recursion
and uses this extension to amalgamate two separated proper patterns.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

















/-- A proper precoloring extends by greedy recursion when there are more
colors than neighbor displacements. The recursion respects all precolored
sites, including those later in the enumeration. -/
theorem exists_properDisplacementColoring_extension_p2mProof_7aa6dfdf02d0 {V : Type*} [AddCommGroup V] [Encodable V]
    {m : ℕ} {neighbors : Finset V} (hzero : 0 ∉ neighbors)
    (hsymm : ∀ w ∈ neighbors, -w ∈ neighbors) (hm : neighbors.card < m)
    {S : Set V} {seed : V → Fin m}
    (hseed : IsProperDisplacementColoringOn neighbors S seed) :
    ∃ x ∈ properDisplacementColorings neighbors m, Set.EqOn x seed S := by
  classical
  have spare (g : V → Fin m) : ∃ c : Fin m, c ∉ neighbors.image g := by
    by_contra! hall
    have hle := Finset.card_le_card (s := Finset.univ) (t := neighbors.image g)
      (fun c _ => hall c)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    exact (not_le_of_gt hm) (hle.trans Finset.card_image_le)
  let code : V → ℕ := Encodable.encode
  let order : WellFounded (fun v u : V => code v < code u) := (measure code).wf
  let forbidden (u : V) (previous : ∀ v, code v < code u → Fin m) (w : V) : Fin m :=
    if u - w ∈ S then seed (u - w)
    else if h : code (u - w) < code u then previous (u - w) h
    else seed u
  let step (u : V) (previous : ∀ v, code v < code u → Fin m) : Fin m :=
    if u ∈ S then seed u else (spare (forbidden u previous)).choose
  let x := order.fix step
  have hstep (u : V) : x u = step u (fun v _ => x v) := order.fix_eq step u
  have hxSeed (u : V) (hu : u ∈ S) : x u = seed u := by
    rw [hstep]
    simp only [step, if_pos hu]
  have hxAvoid (u v : V) (hu : u ∉ S) (hv : v ∈ S ∨ code v < code u)
      (hadj : u - v ∈ neighbors) : x u ≠ x v := by
    intro heq
    apply (spare (forbidden u (fun v _ => x v))).choose_spec
    refine Finset.mem_image.mpr ⟨u - v, hadj, ?_⟩
    have hsub : u - (u - v) = v := by abel
    have hforbidden : forbidden u (fun v _ => x v) (u - v) = x v := by
      dsimp only [forbidden]
      by_cases hvS : v ∈ S
      · simp [hsub, hvS, hxSeed v hvS]
      · have hlt := hv.resolve_left hvS
        simp [hsub, hvS, hlt]
    rw [hforbidden, ← heq, hstep u]
    simp only [step, if_neg hu]
  refine ⟨x, ?_, fun u hu => hxSeed u hu⟩
  intro u _ v _ huv
  have hvu : v - u ∈ neighbors := by simpa only [neg_sub] using hsymm _ huv
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · rw [hxSeed u hu, hxSeed v hv]
      exact hseed u hu v hv huv
    · exact (hxAvoid v u hv (Or.inl hu) hvu).symm
  · by_cases hv : v ∈ S
    · exact hxAvoid u v hu (Or.inl hv) huv
    · have hne : u ≠ v := by
        intro h
        subst v
        exact hzero (by simpa using huv)
      have hcode : code u ≠ code v := fun h => hne (Encodable.encode_injective h)
      rcases lt_or_gt_of_ne hcode with hlt | hlt
      · exact (hxAvoid v u hv (Or.inr hlt) hvu).symm
      · exact hxAvoid u v hu (Or.inr hlt) huv





end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.exists_properDisplacementColoring_extension_p2mProof_7aa6dfdf02d0 := @ContinuousRectangleTilings.exists_properDisplacementColoring_extension_p2mProof_7aa6dfdf02d0
