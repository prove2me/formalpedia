-- Prove2me | Definitions.hex_a9.hex_8d.Def_RectangleTilingsIncidenceRouting
-- name    : RectangleTilingsIncidenceRouting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:37.236825+00:00
-- url     : https://prove2.me/theorems/a98d9104-f13b-504b-88ba-123c3f142315
-- title:
--   RectangleTilingsIncidenceRouting

import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Init

/-!
# Routing a balanced charge on orthant faces

Each vertex sends its charge along a path from a common root. A signed
amount on an edge contributes with opposite signs to its two endpoints.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private def edgeBalance {V A : Type*} [Fintype V] [AddCommGroup A]
    (f : V → V → A) (v : V) : A :=
  (∑ u, f u v) - (∑ u, f v u)

private theorem edgeBalance_add {V A : Type*} [Fintype V] [AddCommGroup A]
    (f g : V → V → A) (v : V) :
    edgeBalance (fun i j => f i j + g i j) v = edgeBalance f v + edgeBalance g v := by
  simp only [edgeBalance, Finset.sum_add_distrib]
  abel

private theorem path_edge_weights {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A]
    {adj : V → V → Prop} {r z : V} (p : Relation.ReflTransGen adj r z) (w : A) :
    ∃ f : V → V → A, (∀ u v, f u v ≠ 0 → adj u v) ∧
      ∀ v, edgeBalance f v = (if v = z then w else 0) - (if v = r then w else 0) := by
  induction p with
  | refl =>
    exact ⟨fun _ _ => 0, fun _ _ h => (h rfl).elim, fun _ => by simp [edgeBalance]⟩
  | @tail s t _ hp ih =>
    obtain ⟨f, hf, hbf⟩ := ih
    let g (u v : V) : A := if u = s ∧ v = t then w else 0
    have hg (u v : V) (h : g u v ≠ 0) : adj u v := by
      by_contra hbad
      exact h (if_neg (fun ⟨hu, hv⟩ => hbad (hu.symm ▸ hv.symm ▸ hp)))
    have hbg (v : V) :
        edgeBalance g v = (if v = t then w else 0) - (if v = s then w else 0) := by
      have hIn : (∑ u, g u v) = if v = t then w else 0 := by
        by_cases ht : v = t <;> simp [g, ht, Finset.sum_ite_eq']
      have hOut : (∑ u, g v u) = if v = s then w else 0 := by
        by_cases hs : v = s <;> simp [g, hs, Finset.sum_ite_eq']
      rw [edgeBalance, hIn, hOut]
    refine ⟨fun u v => f u v + g u v, ?_, ?_⟩
    · intro u v h
      by_contra hne
      apply h
      change f u v + g u v = 0
      rw [not_ne_iff.mp (mt (hf u v) hne), not_ne_iff.mp (mt (hg u v) hne), add_zero]
    · intro v
      rw [edgeBalance_add, hbf, hbg]
      abel

/-- Balanced vertex charges can be expressed as net incoming signed
weights along adjacent edges. -/
theorem exists_edge_weights_of_zero_vertex_sum {V A : Type*}
    [Fintype V] [DecidableEq V] [AddCommGroup A] (adj : V → V → Prop) (r : V)
    (hconn : ∀ v, Relation.ReflTransGen adj r v)
    (charge : V → A) (hzero : ∑ v, charge v = 0) :
    ∃ f : V → V → A, (∀ u v, f u v ≠ 0 → adj u v) ∧
      ∀ v, (∑ u, f u v) - (∑ u, f v u) = charge v := by
  classical
  choose path hp hb using fun z => path_edge_weights (hconn z) (charge z)
  let f (u v : V) := ∑ z, path z u v
  refine ⟨f, ?_, ?_⟩
  · intro u v h
    by_contra hbad
    exact h (Finset.sum_eq_zero (fun z _ => not_ne_iff.mp (mt (hp z u v) hbad)))
  · intro v
    change (∑ u, ∑ z, path z u v) - (∑ u, ∑ z, path z v u) = charge v
    rw [Finset.sum_comm, Finset.sum_comm (f := fun u z => path z v u), ← Finset.sum_sub_distrib]
    change (∑ z, edgeBalance (path z) v) = charge v
    simp only [hb, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ v)]
    by_cases hv : v = r <;> simp [hv, hzero]







end ContinuousRectangleTilings


