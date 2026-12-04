-- Prove2me | Definitions.hex_73.hex_4e.Def_MetricVoting_Transport_Bounds
-- name    : MetricVoting_Transport_Bounds
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:51.615777+00:00
-- url     : https://prove2.me/theorems/734eecfa-f159-5d3b-9f81-9a27b1eebc80
-- title:
--   Elementary finite-transport bounds
-- statement:
--   This module proves the point-mass formula and the transport-through-a-point
--   bound used in the manuscript.

import Definitions.hex_68.hex_de.Def_MetricVoting_Transport_Basic

/-!
# Elementary finite-transport bounds

This module proves the point-mass formula and the transport-through-a-point
bound used in the manuscript.
-/

set_option autoImplicit false

namespace MetricVoting.Transport

open scoped BigOperators ENNReal Classical

noncomputable section

variable {A B : Type*}

namespace Coupling

variable [Fintype A] [Fintype B]
variable {p : PMF A} {q : PMF B}

theorem joint_le_fst (c : Coupling p q) (a : A) (b : B) :
    c.joint (a, b) ≤ p a := by
  calc
    c.joint (a, b) ≤ ∑ y : B, c.joint (a, y) := by
      exact Finset.single_le_sum (f := fun y : B ↦ c.joint (a, y))
        (fun _ _ ↦ zero_le) (Finset.mem_univ b)
    _ = p a := c.fst_marginal a

theorem joint_le_snd (c : Coupling p q) (a : A) (b : B) :
    c.joint (a, b) ≤ q b := by
  calc
    c.joint (a, b) ≤ ∑ x : A, c.joint (x, b) := by
      exact Finset.single_le_sum (f := fun x : A ↦ c.joint (x, b))
        (fun _ _ ↦ zero_le) (Finset.mem_univ a)
    _ = q b := c.snd_marginal b

theorem joint_eq_zero_of_fst_eq_zero (c : Coupling p q) (a : A) (b : B)
    (ha : p a = 0) : c.joint (a, b) = 0 := by
  exact le_antisymm ((joint_le_fst c a b).trans_eq ha) zero_le

theorem joint_eq_zero_of_snd_eq_zero (c : Coupling p q) (a : A) (b : B)
    (hb : q b = 0) : c.joint (a, b) = 0 := by
  exact le_antisymm ((joint_le_snd c a b).trans_eq hb) zero_le

theorem pure_joint_eq_zero {a₀ : A} {b₀ : B}
    (c : Coupling (PMF.pure a₀) (PMF.pure b₀))
    (a : A) (b : B) (h : (a, b) ≠ (a₀, b₀)) :
    c.joint (a, b) = 0 := by
  by_cases ha : a = a₀
  · have hb : b ≠ b₀ := by
      intro hb
      exact h (Prod.ext ha hb)
    apply joint_eq_zero_of_snd_eq_zero c
    simp [PMF.pure_apply, hb]
  · apply joint_eq_zero_of_fst_eq_zero c
    simp [PMF.pure_apply, ha]

theorem pure_joint_apply {a₀ : A} {b₀ : B}
    (c : Coupling (PMF.pure a₀) (PMF.pure b₀)) :
    c.joint (a₀, b₀) = 1 := by
  calc
    c.joint (a₀, b₀) = ∑ z : A × B, c.joint z := by
      symm
      apply Finset.sum_eq_single (a₀, b₀)
      · intro z _ hz
        exact pure_joint_eq_zero c z.1 z.2 hz
      · simp
    _ = 1 := c.joint_sum_eq_one

end Coupling

section PointMass

variable [Fintype A]

theorem transportCost_pure (cost : A → A → ℝ) (a b : A)
    (c : Coupling (PMF.pure a) (PMF.pure b)) :
    transportCost cost c = cost a b := by
  unfold transportCost
  calc
    ∑ x : A, ∑ y : A, probabilityMass c.joint (x, y) * cost x y =
        ∑ y : A, probabilityMass c.joint (a, y) * cost a y := by
      apply Finset.sum_eq_single a
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro y _
        simp [probabilityMass, Coupling.pure_joint_eq_zero c x y (by
          intro hxy
          exact hx (Prod.mk.inj hxy).1)]
      · simp
    _ =
        probabilityMass c.joint (a, b) * cost a b := by
      apply Finset.sum_eq_single b
      · intro y _ hy
        simp [probabilityMass, Coupling.pure_joint_eq_zero c a y (by
          intro hay
          exact hy (Prod.mk.inj hay).2)]
      · simp
    _ = cost a b := by
      simp [probabilityMass, Coupling.pure_joint_apply c]

variable [PseudoMetricSpace A]

/-- EMD between two point masses is the ground distance. -/
@[simp]
theorem emd_pure (a b : A) :
    emd (PMF.pure a) (PMF.pure b) = dist a b := by
  apply le_antisymm
  · exact (emd_le_transportCost _ _
      (Coupling.independent (PMF.pure a) (PMF.pure b))).trans_eq
        (transportCost_pure dist a b _)
  · apply le_csInf (feasibleCosts_nonempty (PMF.pure a) (PMF.pure b))
    rintro x ⟨c, rfl⟩
    exact (transportCost_pure dist a b c).ge

end PointMass

section ThroughPoint

variable [Fintype A] [PseudoMetricSpace A]

/-- Expected distance from a lottery to a fixed point. -/
def expectedDistanceTo (p : PMF A) (o : A) : ℝ :=
  ∑ a : A, probabilityMass p a * dist a o

@[simp]
theorem expectedDistanceTo_pure (a o : A) :
    expectedDistanceTo (PMF.pure a) o = dist a o := by
  unfold expectedDistanceTo
  calc
    ∑ x : A, probabilityMass (PMF.pure a) x * dist x o =
        probabilityMass (PMF.pure a) a * dist a o := by
      apply Finset.sum_eq_single a
      · intro x _ hx
        simp [probabilityMass, PMF.pure_apply, hx]
      · simp
    _ = dist a o := by simp [probabilityMass]

theorem transportCost_independent (p q : PMF A) :
    transportCost dist (Coupling.independent p q) =
      ∑ a : A, ∑ b : A,
        probabilityMass p a * probabilityMass q b * dist a b := by
  simp [transportCost, probabilityMass, Coupling.independent,
    Coupling.independentJoint, ENNReal.toReal_mul]

/-- Sending mass through a fixed point gives the standard elementary upper
bound on finite earth mover distance. -/
theorem emd_le_through_point (p q : PMF A) (o : A) :
    emd p q ≤ expectedDistanceTo p o + expectedDistanceTo q o := by
  calc
    emd p q ≤ transportCost dist (Coupling.independent p q) :=
      emd_le_independent p q
    _ = ∑ a : A, ∑ b : A,
        probabilityMass p a * probabilityMass q b * dist a b :=
      transportCost_independent p q
    _ ≤ ∑ a : A, ∑ b : A,
        probabilityMass p a * probabilityMass q b *
          (dist a o + dist o b) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (dist_triangle a o b)
        (mul_nonneg (probabilityMass_nonneg p a) (probabilityMass_nonneg q b))
    _ = expectedDistanceTo p o + expectedDistanceTo q o := by
      unfold expectedDistanceTo
      have hp := sum_probabilityMass_eq_one p
      have hq := sum_probabilityMass_eq_one q
      calc
        ∑ a : A, ∑ b : A, probabilityMass p a * probabilityMass q b *
              (dist a o + dist o b) =
            (∑ a : A, ∑ b : A,
              probabilityMass p a * probabilityMass q b * dist a o) +
            (∑ a : A, ∑ b : A,
              probabilityMass p a * probabilityMass q b * dist o b) := by
                simp only [mul_add, Finset.sum_add_distrib]
        _ = (∑ a : A, probabilityMass p a * dist a o) +
            (∑ b : A, probabilityMass q b * dist b o) := by
              congr 1
              · apply Finset.sum_congr rfl
                intro a _
                calc
                  ∑ b : A, probabilityMass p a * probabilityMass q b * dist a o =
                      (probabilityMass p a * dist a o) *
                        ∑ b : A, probabilityMass q b := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro b _
                          ring
                  _ = probabilityMass p a * dist a o := by rw [hq, mul_one]
              · calc
                  ∑ a : A, ∑ b : A,
                      probabilityMass p a * probabilityMass q b * dist o b =
                      ∑ a : A, probabilityMass p a *
                        (∑ b : A, probabilityMass q b * dist o b) := by
                          apply Finset.sum_congr rfl
                          intro a _
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl
                          intro b _
                          ring
                  _ = (∑ a : A, probabilityMass p a) *
                        (∑ b : A, probabilityMass q b * dist o b) := by
                          rw [Finset.sum_mul]
                  _ = ∑ b : A, probabilityMass q b * dist o b := by rw [hp, one_mul]
                  _ = ∑ b : A, probabilityMass q b * dist b o := by
                        apply Finset.sum_congr rfl
                        intro b _
                        rw [dist_comm o b]

theorem emd_le_pure_right (p : PMF A) (o : A) :
    emd p (PMF.pure o) ≤ expectedDistanceTo p o := by
  simpa using emd_le_through_point p (PMF.pure o) o

theorem emd_le_pure_left (p : PMF A) (o : A) :
    emd (PMF.pure o) p ≤ expectedDistanceTo p o := by
  rw [emd_symm]
  exact emd_le_pure_right p o

end ThroughPoint

end

end MetricVoting.Transport


