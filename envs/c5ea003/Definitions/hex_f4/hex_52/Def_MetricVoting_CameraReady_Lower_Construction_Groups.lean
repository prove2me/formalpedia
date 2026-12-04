-- Prove2me | Definitions.hex_f4.hex_52.Def_MetricVoting_CameraReady_Lower_Construction_Groups
-- name    : MetricVoting_CameraReady_Lower_Construction_Groups
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:51:21.590304+00:00
-- url     : https://prove2.me/theorems/f452c3a6-7172-5d0f-8093-6ed7af21d546
-- title:
--   Voter groups and candidate coordinates
-- statement:
--   Partitions the voters into groups and relates changes in one candidate coordinate to sums of winner-event probabilities.

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic
import Definitions.hex_a6.hex_bf.Def_MetricVoting_SocialChoice_Privacy

set_option autoImplicit false

namespace MetricVoting.CameraReady.Lower

open scoped Classical BigOperators
noncomputable section

def voterGroup {n q : ℕ} (hq : 0 < q) (v : Fin n) : Fin q :=
  ⟨v.val % q, Nat.mod_lt _ hq⟩

def votersInGroup {n q : ℕ} (hq : 0 < q) (i : Fin q) : Finset (Fin n) :=
  Finset.univ.filter (fun v ↦ voterGroup hq v = i)

theorem votersInGroup_nonempty {n q : ℕ} (hq : 0 < q) (hqn : q ≤ n) (i : Fin q) :
    (votersInGroup (n := n) hq i).Nonempty := by
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hqn⟩, ?_⟩
  simp [votersInGroup, voterGroup, Nat.mod_eq_of_lt i.isLt]

theorem votersInGroup_card {n q b : ℕ} (hq : 0 < q) (hb : (n+q-1)/q ≤ b) (i : Fin q) :
    (votersInGroup (n := n) hq i).card ≤ b := by
  have hn : n ≤ q * b := (ceilDiv_le_iff_le_mul hq).mp hb
  let f (v : ↥(votersInGroup (n := n) hq i)) : Fin b :=
    ⟨v.val.val / q, (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm]; exact v.val.isLt.trans_le hn)⟩
  have hi : Function.Injective f := by
    intro v w hvw
    have hdiv := congrArg Fin.val hvw
    change v.val.val / q = w.val.val / q at hdiv
    have hx (z : ↥(votersInGroup (n := n) hq i)) : z.val.val % q = i.val :=
      congrArg Fin.val ((Finset.mem_filter.mp z.property).2)
    have hv := Nat.mod_add_div v.val.val q
    have hw := Nat.mod_add_div w.val.val q
    rw [hx v, hdiv] at hv
    rw [hx w] at hw
    exact Subtype.ext (Fin.ext (hv.symm.trans hw))
  simpa using Fintype.card_le_of_injective f hi

private def swapCoordinate {I S : Type*} [DecidableEq I] (i : I) :
    ((I → S) × S) ≃ ((I → S) × S) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by rintro ⟨x,t⟩; simp
  right_inv := by rintro ⟨x,t⟩; simp

theorem sum_update {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (i : I) (f : (I → S) → ℝ) :
    (∑ x : I → S, ∑ t : S, f (Function.update x i t)) =
      (Fintype.card S : ℝ) * ∑ x : I → S, f x := by
  have h := Fintype.sum_equiv (swapCoordinate (S := S) i)
    (fun (p : (I → S) × S) ↦ f (Function.update p.1 i p.2))
    (fun p ↦ f p.1) (fun _ ↦ rfl)
  simpa [Fintype.sum_prod_type, Finset.mul_sum] using h

theorem sum_event_fibers {C S : Type*} [Fintype C] [Fintype S] (p : Lottery C) (f : C → S) :
    ∑ t : S, releasedWinnerProbability p {c | f c = t} = 1 := by
  classical
  unfold releasedWinnerProbability Lottery.eventProbability
  rw [Finset.sum_comm, ← Lottery.sum_realMass_eq_one p]
  apply Finset.sum_congr rfl
  intro c _
  simp [Set.indicator_apply]

end
end MetricVoting.CameraReady.Lower


