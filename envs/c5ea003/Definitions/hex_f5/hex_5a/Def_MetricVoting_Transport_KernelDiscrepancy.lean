-- Prove2me | Definitions.hex_f5.hex_5a.Def_MetricVoting_Transport_KernelDiscrepancy
-- name    : MetricVoting_Transport_KernelDiscrepancy
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:59:24.101204+00:00
-- url     : https://prove2.me/theorems/f55a691f-3a3f-55f7-86e2-e3d32a2e8c29
-- title:
--   Transporting discrepancy between finite kernel mixtures
-- statement:
--   This module formalizes the transport plan used in the sensitivity proof.  The
--   common mass of two state distributions is coupled through the same kernel.
--   Only the unmatched state mass is routed through a fixed point.

import Definitions.hex_51.hex_26.Def_MetricVoting_Gibbs_Rule
import Definitions.hex_73.hex_4e.Def_MetricVoting_Transport_Bounds
import Definitions.hex_c1.hex_3a.Def_MetricVoting_Transport_Triangle

/-!
# Transporting discrepancy between finite kernel mixtures

This module formalizes the transport plan used in the sensitivity proof.  The
common mass of two state distributions is coupled through the same kernel.
Only the unmatched state mass is routed through a fixed point.
-/

set_option autoImplicit false

namespace MetricVoting.Transport

open scoped BigOperators ENNReal Classical

noncomputable section

universe u v

variable {Ω : Type u} {C : Type v}

section Finite

variable [Fintype Ω] [Fintype C]

/-- State mass shared by two finite lotteries. -/
def commonStateMass (π π' : Lottery Ω) (ω : Ω) : ENNReal :=
  min (π ω) (π' ω)

/-- State mass present on the first side but not the second. -/
def excessStateMass (π π' : Lottery Ω) (ω : Ω) : ENNReal :=
  π ω - π' ω

/-- Candidate mass induced by the common state mass. -/
def commonCandidateMass (π π' : Lottery Ω) (p : Ω → Lottery C) (c : C) : ENNReal :=
  ∑ ω : Ω, commonStateMass π π' ω * p ω c

/-- Candidate mass induced by the one-sided excess state mass. -/
def excessCandidateMass (π π' : Lottery Ω) (p : Ω → Lottery C) (c : C) : ENNReal :=
  ∑ ω : Ω, excessStateMass π π' ω * p ω c

theorem commonStateMass_add_excessStateMass
    (π π' : Lottery Ω) (ω : Ω) :
    commonStateMass π π' ω + excessStateMass π π' ω = π ω := by
  simpa [commonStateMass, excessStateMass, add_comm] using
    (tsub_add_min (a := π ω) (b := π' ω))

theorem sum_commonStateMass_add_sum_excessStateMass
    (π π' : Lottery Ω) :
    (∑ ω : Ω, commonStateMass π π' ω) +
        ∑ ω : Ω, excessStateMass π π' ω = 1 := by
  rw [← Finset.sum_add_distrib]
  simp_rw [commonStateMass_add_excessStateMass]
  exact sum_apply_eq_one π

theorem sum_excessStateMass_comm (π π' : Lottery Ω) :
    (∑ ω : Ω, excessStateMass π π' ω) =
      ∑ ω : Ω, excessStateMass π' π ω := by
  have hleft := sum_commonStateMass_add_sum_excessStateMass π π'
  have hright := sum_commonStateMass_add_sum_excessStateMass π' π
  have hcommon :
      (∑ ω : Ω, commonStateMass π π' ω) =
        ∑ ω : Ω, commonStateMass π' π ω := by
    apply Finset.sum_congr rfl
    intro ω _
    simp [commonStateMass, min_comm]
  rw [← hcommon] at hright
  have hcommonTop : (∑ ω : Ω, commonStateMass π π' ω) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      (∑ ω : Ω, commonStateMass π π' ω) ≤
          (∑ ω : Ω, commonStateMass π π' ω) +
            ∑ ω : Ω, excessStateMass π π' ω := le_add_right le_rfl
      _ = 1 := hleft
  apply (ENNReal.add_left_inj hcommonTop).mp
  simpa [add_comm] using hleft.trans hright.symm

theorem commonCandidateMass_add_excessCandidateMass
    (π π' : Lottery Ω) (p : Ω → Lottery C) (c : C) :
    commonCandidateMass π π' p c + excessCandidateMass π π' p c =
      Lottery.kernelMixture π p c := by
  rw [commonCandidateMass, excessCandidateMass, ← Finset.sum_add_distrib]
  simp_rw [← add_mul, commonStateMass_add_excessStateMass]
  exact (Lottery.kernelMixture_apply π p c).symm

theorem sum_commonCandidateMass (π π' : Lottery Ω) (p : Ω → Lottery C) :
    (∑ c : C, commonCandidateMass π π' p c) =
      ∑ ω : Ω, commonStateMass π π' ω := by
  simp only [commonCandidateMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.mul_sum, sum_apply_eq_one, mul_one]

theorem sum_excessCandidateMass (π π' : Lottery Ω) (p : Ω → Lottery C) :
    (∑ c : C, excessCandidateMass π π' p c) =
      ∑ ω : Ω, excessStateMass π π' ω := by
  simp only [excessCandidateMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.mul_sum, sum_apply_eq_one, mul_one]

/-- The intermediate lottery keeps the common kernel mass in place and puts
all unmatched mass at `o`. -/
def discrepancyMiddle (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) : Lottery C :=
  PMF.ofFintype
    (fun c ↦ commonCandidateMass π π' p c +
      if c = o then ∑ ω : Ω, excessStateMass π π' ω else 0)
    (by
      rw [Finset.sum_add_distrib, sum_commonCandidateMass]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact sum_commonStateMass_add_sum_excessStateMass π π')

@[simp]
theorem discrepancyMiddle_apply
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o c : C) :
    discrepancyMiddle π π' p o c =
      commonCandidateMass π π' p c +
        if c = o then ∑ ω : Ω, excessStateMass π π' ω else 0 :=
  rfl

/-- Joint mass moving the first mixture to the intermediate lottery. -/
def discrepancyLeftJointMass
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) (z : C × C) : ENNReal :=
  (if z.1 = z.2 then commonCandidateMass π π' p z.1 else 0) +
    if z.2 = o then excessCandidateMass π π' p z.1 else 0

def discrepancyLeftJoint
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) : Lottery (C × C) :=
  PMF.ofFintype (discrepancyLeftJointMass π π' p o) (by
    rw [Fintype.sum_prod_type]
    calc
      (∑ a : C, ∑ b : C, discrepancyLeftJointMass π π' p o (a, b)) =
          ∑ a : C,
            (commonCandidateMass π π' p a + excessCandidateMass π π' p a) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [discrepancyLeftJointMass, Prod.fst, Prod.snd,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      _ = ∑ a : C, Lottery.kernelMixture π p a := by
        apply Finset.sum_congr rfl
        intro a _
        exact commonCandidateMass_add_excessCandidateMass π π' p a
      _ = 1 := sum_apply_eq_one (Lottery.kernelMixture π p))

@[simp]
theorem discrepancyLeftJoint_apply
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o a b : C) :
    discrepancyLeftJoint π π' p o (a, b) =
      (if a = b then commonCandidateMass π π' p a else 0) +
        if b = o then excessCandidateMass π π' p a else 0 :=
  rfl

/-- The first half of the unmatched-mass transport plan. -/
def discrepancyLeftCoupling
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) :
    Coupling (Lottery.kernelMixture π p) (discrepancyMiddle π π' p o) where
  joint := discrepancyLeftJoint π π' p o
  fst_marginal a := by
    simp only [discrepancyLeftJoint_apply, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simpa only [Lottery.kernelMixture_apply] using
      commonCandidateMass_add_excessCandidateMass π π' p a
  snd_marginal b := by
    simp only [discrepancyLeftJoint_apply, Finset.sum_add_distrib]
    by_cases hb : b = o
    · subst b
      simp [sum_excessCandidateMass]
    · simp [hb]

/-- Joint mass moving the intermediate lottery to the second mixture. -/
def discrepancyRightJointMass
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) (z : C × C) : ENNReal :=
  (if z.1 = z.2 then commonCandidateMass π π' p z.2 else 0) +
    if z.1 = o then excessCandidateMass π' π p z.2 else 0

def discrepancyRightJoint
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) : Lottery (C × C) :=
  PMF.ofFintype (discrepancyRightJointMass π π' p o) (by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      (∑ b : C, ∑ a : C, discrepancyRightJointMass π π' p o (a, b)) =
          ∑ b : C,
            (commonCandidateMass π π' p b + excessCandidateMass π' π p b) := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [discrepancyRightJointMass, Prod.fst, Prod.snd,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      _ = ∑ b : C, Lottery.kernelMixture π' p b := by
        apply Finset.sum_congr rfl
        intro b _
        have hcommon : commonCandidateMass π π' p b =
            commonCandidateMass π' π p b := by
          apply Finset.sum_congr rfl
          intro ω _
          simp [commonCandidateMass, commonStateMass, min_comm]
        rw [hcommon]
        exact commonCandidateMass_add_excessCandidateMass π' π p b
      _ = 1 := sum_apply_eq_one (Lottery.kernelMixture π' p))

@[simp]
theorem discrepancyRightJoint_apply
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o a b : C) :
    discrepancyRightJoint π π' p o (a, b) =
      (if a = b then commonCandidateMass π π' p b else 0) +
        if a = o then excessCandidateMass π' π p b else 0 :=
  rfl

/-- The second half of the unmatched-mass transport plan. -/
def discrepancyRightCoupling
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) :
    Coupling (discrepancyMiddle π π' p o) (Lottery.kernelMixture π' p) where
  joint := discrepancyRightJoint π π' p o
  fst_marginal a := by
    simp only [discrepancyRightJoint_apply, Finset.sum_add_distrib]
    by_cases ha : a = o
    · subst a
      simp [sum_excessCandidateMass, sum_excessStateMass_comm]
    · simp [ha]
  snd_marginal b := by
    simp only [discrepancyRightJoint_apply, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hcommon : commonCandidateMass π π' p b =
        commonCandidateMass π' π p b := by
      apply Finset.sum_congr rfl
      intro ω _
      simp [commonCandidateMass, commonStateMass, min_comm]
    rw [hcommon]
    simpa only [Lottery.kernelMixture_apply] using
      commonCandidateMass_add_excessCandidateMass π' π p b

theorem excessCandidateMass_ne_top
    (π π' : Lottery Ω) (p : Ω → Lottery C) (c : C) :
    excessCandidateMass π π' p c ≠ ⊤ := by
  rw [excessCandidateMass, ENNReal.sum_ne_top]
  intro ω _
  apply ENNReal.mul_ne_top
  · exact ne_top_of_le_ne_top (π.apply_ne_top ω) (tsub_le_self)
  · exact (p ω).apply_ne_top c

theorem toReal_excessCandidateMass
    (π π' : Lottery Ω) (p : Ω → Lottery C) (c : C) :
    (excessCandidateMass π π' p c).toReal =
      ∑ ω : Ω, (excessStateMass π π' ω).toReal * (p ω c).toReal := by
  rw [excessCandidateMass, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro ω _
    rw [ENNReal.toReal_mul]
  · intro ω _
    apply ENNReal.mul_ne_top
    · exact ne_top_of_le_ne_top (π.apply_ne_top ω) tsub_le_self
    · exact (p ω).apply_ne_top c

theorem transportCost_discrepancyLeftCoupling
    [PseudoMetricSpace C]
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) :
    transportCost dist (discrepancyLeftCoupling π π' p o) =
      ∑ ω : Ω, (excessStateMass π π' ω).toReal * expectedDistanceTo (p ω) o := by
  rw [transportCost]
  calc
    (∑ a : C, ∑ b : C,
        probabilityMass (discrepancyLeftCoupling π π' p o).joint (a, b) * dist a b) =
        ∑ a : C, (excessCandidateMass π π' p a).toReal * dist a o := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a = o
      · subst a
        simp only [dist_self, mul_zero]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb : b = o
        · subst b
          simp
        · simp [probabilityMass, discrepancyLeftCoupling,
            discrepancyLeftJoint_apply, hb, Ne.symm hb]
      · rw [Finset.sum_eq_single o]
        · simp [probabilityMass, discrepancyLeftCoupling,
            discrepancyLeftJoint_apply, ha]
        · intro b _ hb
          by_cases hab : a = b
          · subst b
            simp
          · simp [probabilityMass, discrepancyLeftCoupling,
              discrepancyLeftJoint_apply, hab, hb]
        · simp
    _ = ∑ ω : Ω,
        (excessStateMass π π' ω).toReal * expectedDistanceTo (p ω) o := by
      simp_rw [toReal_excessCandidateMass]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [expectedDistanceTo, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp only [probabilityMass]
      ring

theorem transportCost_discrepancyRightCoupling
    [PseudoMetricSpace C]
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) :
    transportCost dist (discrepancyRightCoupling π π' p o) =
      ∑ ω : Ω, (excessStateMass π' π ω).toReal * expectedDistanceTo (p ω) o := by
  rw [transportCost]
  calc
    (∑ a : C, ∑ b : C,
        probabilityMass (discrepancyRightCoupling π π' p o).joint (a, b) * dist a b) =
        ∑ b : C, (excessCandidateMass π' π p b).toReal * dist o b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b = o
      · subst b
        simp only [dist_self, mul_zero]
        apply Finset.sum_eq_zero
        intro a _
        by_cases ha : a = o
        · subst a
          simp
        · simp [probabilityMass, discrepancyRightCoupling,
            discrepancyRightJoint_apply, ha, Ne.symm ha]
      · rw [Finset.sum_eq_single o]
        · simp [probabilityMass, discrepancyRightCoupling,
            discrepancyRightJoint_apply, hb, Ne.symm hb]
        · intro a _ ha
          by_cases hab : a = b
          · subst a
            simp
          · simp [probabilityMass, discrepancyRightCoupling,
              discrepancyRightJoint_apply, hab, ha]
        · simp
    _ = ∑ b : C, (excessCandidateMass π' π p b).toReal * dist b o := by
      apply Finset.sum_congr rfl
      intro b _
      rw [dist_comm]
    _ = ∑ ω : Ω,
        (excessStateMass π' π ω).toReal * expectedDistanceTo (p ω) o := by
      simp_rw [toReal_excessCandidateMass]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [expectedDistanceTo, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp only [probabilityMass]
      ring

theorem toReal_excessStateMass
    (π π' : Lottery Ω) (ω : Ω) :
    (excessStateMass π π' ω).toReal =
      max (Lottery.realMass π ω - Lottery.realMass π' ω) 0 := by
  by_cases h : π' ω ≤ π ω
  · rw [excessStateMass, ENNReal.toReal_sub_of_le h (π.apply_ne_top ω)]
    simp only [Lottery.realMass]
    rw [max_eq_left]
    exact sub_nonneg.mpr (ENNReal.toReal_mono (π.apply_ne_top ω) h)
  · have hle : π ω ≤ π' ω := le_of_not_ge h
    rw [excessStateMass, tsub_eq_zero_of_le hle]
    simp only [ENNReal.toReal_zero, Lottery.realMass]
    rw [max_eq_right]
    exact sub_nonpos.mpr (ENNReal.toReal_mono (π'.apply_ne_top ω) hle)

/-- Kernel-mixture transport bound obtained by coupling common state mass and
routing only one-sided excess mass through `o`. -/
theorem emd_kernelMixture_le_weighted_excess
    [PseudoMetricSpace C]
    (π π' : Lottery Ω) (p : Ω → Lottery C) (o : C) :
    emd (Lottery.kernelMixture π p) (Lottery.kernelMixture π' p) ≤
      (∑ ω : Ω,
        max (Lottery.realMass π ω - Lottery.realMass π' ω) 0 *
          expectedDistanceTo (p ω) o) +
      ∑ ω : Ω,
        max (Lottery.realMass π' ω - Lottery.realMass π ω) 0 *
          expectedDistanceTo (p ω) o := by
  calc
    emd (Lottery.kernelMixture π p) (Lottery.kernelMixture π' p) ≤
        emd (Lottery.kernelMixture π p) (discrepancyMiddle π π' p o) +
          emd (discrepancyMiddle π π' p o) (Lottery.kernelMixture π' p) :=
      emd_triangle _ _ _
    _ ≤ transportCost dist (discrepancyLeftCoupling π π' p o) +
          transportCost dist (discrepancyRightCoupling π π' p o) :=
      add_le_add
        (emd_le_transportCost _ _ (discrepancyLeftCoupling π π' p o))
        (emd_le_transportCost _ _ (discrepancyRightCoupling π π' p o))
    _ = _ := by
      rw [transportCost_discrepancyLeftCoupling,
        transportCost_discrepancyRightCoupling]
      simp_rw [toReal_excessStateMass]

end Finite

end

end MetricVoting.Transport


