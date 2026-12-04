-- Prove2me | Definitions.hex_fb.hex_01.Def_MetricVoting_Transport_Mixing
-- name    : MetricVoting_Transport_Mixing
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:48.914906+00:00
-- url     : https://prove2.me/theorems/fb010f77-f6c2-5a12-83e7-9edb4647d893
-- title:
--   Convex mixtures of finite lotteries and couplings

import Definitions.hex_68.hex_de.Def_MetricVoting_Transport_Basic

/-!
# Convex mixtures of finite lotteries and couplings
-/

set_option autoImplicit false

namespace MetricVoting.Transport

open scoped BigOperators ENNReal Classical NNReal

noncomputable section

variable {A B : Type*}

/-- Convex mixture of two finite `PMF`s. -/
def mixPMF [Fintype A] (t : ℝ≥0) (ht : t ≤ 1) (p q : PMF A) : PMF A :=
  PMF.ofFintype
    (fun a ↦ (t : ENNReal) * p a + ((1 - t : ℝ≥0) : ENNReal) * q a)
    (by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_apply_eq_one p, sum_apply_eq_one q, mul_one, mul_one]
      norm_cast
      exact add_tsub_cancel_of_le ht)

@[simp]
theorem mixPMF_apply [Fintype A] (t : ℝ≥0) (ht : t ≤ 1)
    (p q : PMF A) (a : A) :
    mixPMF t ht p q a =
      (t : ENNReal) * p a + ((1 - t : ℝ≥0) : ENNReal) * q a :=
  rfl

theorem probabilityMass_mixPMF [Fintype A] (t : ℝ≥0) (ht : t ≤ 1)
    (p q : PMF A) (a : A) :
    probabilityMass (mixPMF t ht p q) a =
      (t : ℝ) * probabilityMass p a +
        ((1 - t : ℝ≥0) : ℝ) * probabilityMass q a := by
  have htTop : (t : ENNReal) ≠ ⊤ := by simp
  have hsubTop : ((1 - t : ℝ≥0) : ENNReal) ≠ ⊤ := by simp
  have hleftTop : (t : ENNReal) * p a ≠ ⊤ :=
    ENNReal.mul_ne_top htTop (p.apply_ne_top a)
  have hrightTop : ((1 - t : ℝ≥0) : ENNReal) * q a ≠ ⊤ :=
    ENNReal.mul_ne_top hsubTop (q.apply_ne_top a)
  unfold probabilityMass
  rw [mixPMF_apply]
  rw [ENNReal.toReal_add hleftTop hrightTop]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]

namespace Coupling

variable [Fintype A] [Fintype B]
variable {p₁ p₂ : PMF A} {q₁ q₂ : PMF B}

/-- Pointwise mixture of two joint distributions is a coupling of the mixed
marginals. -/
def mix (t : ℝ≥0) (ht : t ≤ 1)
    (c₁ : Coupling p₁ q₁) (c₂ : Coupling p₂ q₂) :
    Coupling (mixPMF t ht p₁ p₂) (mixPMF t ht q₁ q₂) where
  joint := mixPMF t ht c₁.joint c₂.joint
  fst_marginal a := by
    simp only [mixPMF_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [c₁.fst_marginal a, c₂.fst_marginal a]
  snd_marginal b := by
    simp only [mixPMF_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [c₁.snd_marginal b, c₂.snd_marginal b]

end Coupling

section Cost

variable [Fintype A] [Fintype B]
variable {p₁ p₂ : PMF A} {q₁ q₂ : PMF B}

theorem transportCost_mix (t : ℝ≥0) (ht : t ≤ 1)
    (cost : A → B → ℝ)
    (c₁ : Coupling p₁ q₁) (c₂ : Coupling p₂ q₂) :
    transportCost cost (Coupling.mix t ht c₁ c₂) =
      (t : ℝ) * transportCost cost c₁ +
        ((1 - t : ℝ≥0) : ℝ) * transportCost cost c₂ := by
  simp only [transportCost, probabilityMass_mixPMF, Coupling.mix]
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

end Cost

section EMD

variable [Fintype A] [PseudoMetricSpace A]

/-- Earth mover distance is convex under a common mixture weight. -/
theorem emd_mix_le (t : ℝ≥0) (ht : t ≤ 1)
    (p₁ p₂ q₁ q₂ : PMF A) :
    emd (mixPMF t ht p₁ p₂) (mixPMF t ht q₁ q₂) ≤
      (t : ℝ) * emd p₁ q₁ + ((1 - t : ℝ≥0) : ℝ) * emd p₂ q₂ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨x₁, hx₁, hx₁lt⟩ :=
    Real.lt_sInf_add_pos (feasibleCosts_nonempty p₁ q₁) hε
  obtain ⟨c₁, rfl⟩ := hx₁
  obtain ⟨x₂, hx₂, hx₂lt⟩ :=
    Real.lt_sInf_add_pos (feasibleCosts_nonempty p₂ q₂) hε
  obtain ⟨c₂, rfl⟩ := hx₂
  calc
    emd (mixPMF t ht p₁ p₂) (mixPMF t ht q₁ q₂) ≤
        transportCost dist (Coupling.mix t ht c₁ c₂) :=
      emd_le_transportCost _ _ _
    _ = (t : ℝ) * transportCost dist c₁ +
          ((1 - t : ℝ≥0) : ℝ) * transportCost dist c₂ :=
      transportCost_mix t ht dist c₁ c₂
    _ ≤ (t : ℝ) * (emd p₁ q₁ + ε) +
          ((1 - t : ℝ≥0) : ℝ) * (emd p₂ q₂ + ε) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hx₁lt.le (by positivity))
        (mul_le_mul_of_nonneg_left hx₂lt.le (by positivity))
    _ = (t : ℝ) * emd p₁ q₁ +
          ((1 - t : ℝ≥0) : ℝ) * emd p₂ q₂ + ε := by
      rw [NNReal.coe_sub ht]
      norm_num
      ring

end EMD

end

end MetricVoting.Transport


