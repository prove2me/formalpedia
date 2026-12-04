-- Prove2me | Definitions.hex_dc.hex_e9.Def_MetricVoting_Transport_Gluing
-- name    : MetricVoting_Transport_Gluing
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:28:57.826634+00:00
-- url     : https://prove2.me/theorems/dce965dd-65bf-5935-9686-1352d4f74a21
-- title:
--   Gluing finite couplings
-- statement:
--   The finite gluing construction composes a coupling of `p` with `q` and a
--   coupling of `q` with `r`.  Zero atoms of the common marginal are handled by
--   the `ENNReal` convention `0 * ⊤ = 0`; the marginal equations show that every
--   numerator above such an atom is zero.

import Definitions.hex_73.hex_4e.Def_MetricVoting_Transport_Bounds

/-!
# Gluing finite couplings

The finite gluing construction composes a coupling of `p` with `q` and a
coupling of `q` with `r`.  Zero atoms of the common marginal are handled by
the `ENNReal` convention `0 * ⊤ = 0`; the marginal equations show that every
numerator above such an atom is zero.
-/

set_option autoImplicit false

namespace MetricVoting.Transport

open scoped BigOperators ENNReal Classical

noncomputable section

variable {A B C : Type*}

namespace Coupling

variable [Fintype A] [Fintype B] [Fintype C]
variable {p : PMF A} {q : PMF B} {r : PMF C}

/-- The mass assigned to a triple in the finite gluing construction. -/
def glueWeight (c₁ : Coupling p q) (c₂ : Coupling q r)
    (a : A) (b : B) (c : C) : ENNReal :=
  c₁.joint (a, b) * c₂.joint (b, c) * (q b)⁻¹

theorem glueWeight_eq_zero_of_common_eq_zero
    (c₁ : Coupling p q) (c₂ : Coupling q r)
    (a : A) (b : B) (c : C) (hb : q b = 0) :
    glueWeight c₁ c₂ a b c = 0 := by
  rw [glueWeight, c₁.joint_eq_zero_of_snd_eq_zero a b hb]
  simp

theorem glueWeight_ne_top
    (c₁ : Coupling p q) (c₂ : Coupling q r)
    (a : A) (b : B) (c : C) :
    glueWeight c₁ c₂ a b c ≠ ⊤ := by
  by_cases hb : q b = 0
  · simp [glueWeight_eq_zero_of_common_eq_zero c₁ c₂ a b c hb]
  · unfold glueWeight
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (c₁.joint.apply_ne_top (a, b))
        (c₂.joint.apply_ne_top (b, c)))
      (ENNReal.inv_ne_top.mpr hb)

theorem sum_glueWeight_right
    (c₁ : Coupling p q) (c₂ : Coupling q r) (a : A) (b : B) :
    ∑ c : C, glueWeight c₁ c₂ a b c = c₁.joint (a, b) := by
  by_cases hb : q b = 0
  · simp [glueWeight_eq_zero_of_common_eq_zero c₁ c₂, hb,
      c₁.joint_eq_zero_of_snd_eq_zero a b hb]
  · calc
      ∑ c : C, glueWeight c₁ c₂ a b c =
          (c₁.joint (a, b) * (q b)⁻¹) *
            ∑ c : C, c₂.joint (b, c) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        simp only [glueWeight]
        ac_rfl
      _ = (c₁.joint (a, b) * (q b)⁻¹) * q b := by
        rw [c₂.fst_marginal b]
      _ = c₁.joint (a, b) := by
        rw [mul_assoc, ENNReal.inv_mul_cancel hb (q.apply_ne_top b), mul_one]

theorem sum_glueWeight_left
    (c₁ : Coupling p q) (c₂ : Coupling q r) (b : B) (c : C) :
    ∑ a : A, glueWeight c₁ c₂ a b c = c₂.joint (b, c) := by
  by_cases hb : q b = 0
  · have hzero := c₂.joint_eq_zero_of_fst_eq_zero b c hb
    simp [glueWeight_eq_zero_of_common_eq_zero c₁ c₂, hb, hzero]
  · calc
      ∑ a : A, glueWeight c₁ c₂ a b c =
          (∑ a : A, c₁.joint (a, b)) *
            (c₂.joint (b, c) * (q b)⁻¹) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        simp only [glueWeight]
        ac_rfl
      _ = q b * (c₂.joint (b, c) * (q b)⁻¹) := by
        rw [c₁.snd_marginal b]
      _ = c₂.joint (b, c) := by
        calc
          q b * (c₂.joint (b, c) * (q b)⁻¹) =
              (q b * (q b)⁻¹) * c₂.joint (b, c) := by ac_rfl
          _ = 1 * c₂.joint (b, c) := by
            rw [ENNReal.mul_inv_cancel hb (q.apply_ne_top b)]
          _ = c₂.joint (b, c) := one_mul _

/-- The `(a,c)` mass obtained by summing out the common coordinate. -/
def gluedMass (c₁ : Coupling p q) (c₂ : Coupling q r) (z : A × C) : ENNReal :=
  ∑ b : B, glueWeight c₁ c₂ z.1 b z.2

theorem sum_gluedMass_fst
    (c₁ : Coupling p q) (c₂ : Coupling q r) (a : A) :
    ∑ c : C, gluedMass c₁ c₂ (a, c) = p a := by
  calc
    ∑ c : C, gluedMass c₁ c₂ (a, c) =
        ∑ b : B, ∑ c : C, glueWeight c₁ c₂ a b c := by
      simp only [gluedMass]
      exact Finset.sum_comm
    _ = ∑ b : B, c₁.joint (a, b) := by
      apply Finset.sum_congr rfl
      intro b _
      exact sum_glueWeight_right c₁ c₂ a b
    _ = p a := c₁.fst_marginal a

theorem sum_gluedMass_snd
    (c₁ : Coupling p q) (c₂ : Coupling q r) (c : C) :
    ∑ a : A, gluedMass c₁ c₂ (a, c) = r c := by
  calc
    ∑ a : A, gluedMass c₁ c₂ (a, c) =
        ∑ b : B, ∑ a : A, glueWeight c₁ c₂ a b c := by
      simp only [gluedMass]
      exact Finset.sum_comm
    _ = ∑ b : B, c₂.joint (b, c) := by
      apply Finset.sum_congr rfl
      intro b _
      exact sum_glueWeight_left c₁ c₂ b c
    _ = r c := c₂.snd_marginal c

/-- Joint PMF obtained by finite gluing. -/
def gluedJoint (c₁ : Coupling p q) (c₂ : Coupling q r) : PMF (A × C) :=
  PMF.ofFintype (gluedMass c₁ c₂) (by
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : A, ∑ c : C, gluedMass c₁ c₂ (a, c) =
          ∑ a : A, p a := by
        apply Finset.sum_congr rfl
        intro a _
        exact sum_gluedMass_fst c₁ c₂ a
      _ = 1 := sum_apply_eq_one p)

@[simp]
theorem gluedJoint_apply
    (c₁ : Coupling p q) (c₂ : Coupling q r) (a : A) (c : C) :
    gluedJoint c₁ c₂ (a, c) = gluedMass c₁ c₂ (a, c) :=
  rfl

/-- Compose two finite couplings along their common marginal. -/
def glue (c₁ : Coupling p q) (c₂ : Coupling q r) : Coupling p r where
  joint := gluedJoint c₁ c₂
  fst_marginal a := sum_gluedMass_fst c₁ c₂ a
  snd_marginal c := sum_gluedMass_snd c₁ c₂ c

theorem sum_toReal_glueWeight_right
    (c₁ : Coupling p q) (c₂ : Coupling q r) (a : A) (b : B) :
    ∑ c : C, (glueWeight c₁ c₂ a b c).toReal =
      probabilityMass c₁.joint (a, b) := by
  unfold probabilityMass
  calc
    ∑ c : C, (glueWeight c₁ c₂ a b c).toReal =
        (∑ c : C, glueWeight c₁ c₂ a b c).toReal :=
      (ENNReal.toReal_sum (fun c _ ↦ glueWeight_ne_top c₁ c₂ a b c)).symm
    _ = (c₁.joint (a, b)).toReal := by
      rw [sum_glueWeight_right]

theorem sum_toReal_glueWeight_left
    (c₁ : Coupling p q) (c₂ : Coupling q r) (b : B) (c : C) :
    ∑ a : A, (glueWeight c₁ c₂ a b c).toReal =
      probabilityMass c₂.joint (b, c) := by
  unfold probabilityMass
  calc
    ∑ a : A, (glueWeight c₁ c₂ a b c).toReal =
        (∑ a : A, glueWeight c₁ c₂ a b c).toReal :=
      (ENNReal.toReal_sum (fun a _ ↦ glueWeight_ne_top c₁ c₂ a b c)).symm
    _ = (c₂.joint (b, c)).toReal := by
      rw [sum_glueWeight_left]

theorem probabilityMass_glue
    (c₁ : Coupling p q) (c₂ : Coupling q r) (a : A) (c : C) :
    probabilityMass (glue c₁ c₂).joint (a, c) =
      ∑ b : B, (glueWeight c₁ c₂ a b c).toReal := by
  unfold probabilityMass glue gluedJoint gluedMass
  exact ENNReal.toReal_sum (fun b _ ↦ glueWeight_ne_top c₁ c₂ a b c)

end Coupling

section MetricCost

variable [Fintype A] [PseudoMetricSpace A]
variable {p q r : PMF A}

theorem glue_first_cost (c₁ : Coupling p q) (c₂ : Coupling q r) :
    (∑ a : A, ∑ c : A, ∑ b : A,
      (Coupling.glueWeight c₁ c₂ a b c).toReal * dist a b) =
      transportCost dist c₁ := by
  unfold transportCost
  calc
    ∑ a : A, ∑ c : A, ∑ b : A,
        (Coupling.glueWeight c₁ c₂ a b c).toReal * dist a b =
        ∑ a : A, ∑ b : A, ∑ c : A,
          (Coupling.glueWeight c₁ c₂ a b c).toReal * dist a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ a : A, ∑ b : A,
        (∑ c : A, (Coupling.glueWeight c₁ c₂ a b c).toReal) * dist a b := by
      simp_rw [Finset.sum_mul]
    _ = ∑ a : A, ∑ b : A,
        probabilityMass c₁.joint (a, b) * dist a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Coupling.sum_toReal_glueWeight_right]

theorem glue_second_cost (c₁ : Coupling p q) (c₂ : Coupling q r) :
    (∑ a : A, ∑ c : A, ∑ b : A,
      (Coupling.glueWeight c₁ c₂ a b c).toReal * dist b c) =
      transportCost dist c₂ := by
  unfold transportCost
  calc
    ∑ a : A, ∑ c : A, ∑ b : A,
        (Coupling.glueWeight c₁ c₂ a b c).toReal * dist b c =
        ∑ c : A, ∑ a : A, ∑ b : A,
          (Coupling.glueWeight c₁ c₂ a b c).toReal * dist b c :=
      Finset.sum_comm
    _ = ∑ c : A, ∑ b : A, ∑ a : A,
          (Coupling.glueWeight c₁ c₂ a b c).toReal * dist b c := by
      apply Finset.sum_congr rfl
      intro c _
      exact Finset.sum_comm
    _ = ∑ b : A, ∑ c : A, ∑ a : A,
          (Coupling.glueWeight c₁ c₂ a b c).toReal * dist b c :=
      Finset.sum_comm
    _ = ∑ b : A, ∑ c : A,
        (∑ a : A, (Coupling.glueWeight c₁ c₂ a b c).toReal) * dist b c := by
      simp_rw [Finset.sum_mul]
    _ = ∑ b : A, ∑ c : A,
        probabilityMass c₂.joint (b, c) * dist b c := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      rw [Coupling.sum_toReal_glueWeight_left]

/-- The glued coupling has cost at most the sum of the two input costs. -/
theorem transportCost_glue_le (c₁ : Coupling p q) (c₂ : Coupling q r) :
    transportCost dist (Coupling.glue c₁ c₂) ≤
      transportCost dist c₁ + transportCost dist c₂ := by
  calc
    transportCost dist (Coupling.glue c₁ c₂) =
        ∑ a : A, ∑ c : A, ∑ b : A,
          (Coupling.glueWeight c₁ c₂ a b c).toReal * dist a c := by
      unfold transportCost
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      rw [Coupling.probabilityMass_glue, Finset.sum_mul]
    _ ≤ ∑ a : A, ∑ c : A, ∑ b : A,
          (Coupling.glueWeight c₁ c₂ a b c).toReal *
            (dist a b + dist b c) := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (dist_triangle a b c) ENNReal.toReal_nonneg
    _ = (∑ a : A, ∑ c : A, ∑ b : A,
          (Coupling.glueWeight c₁ c₂ a b c).toReal * dist a b) +
        (∑ a : A, ∑ c : A, ∑ b : A,
          (Coupling.glueWeight c₁ c₂ a b c).toReal * dist b c) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ = transportCost dist c₁ + transportCost dist c₂ := by
      rw [glue_first_cost, glue_second_cost]

end MetricCost

end

end MetricVoting.Transport


