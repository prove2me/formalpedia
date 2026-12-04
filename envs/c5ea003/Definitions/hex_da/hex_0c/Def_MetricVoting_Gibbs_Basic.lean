-- Prove2me | Definitions.hex_da.hex_0c.Def_MetricVoting_Gibbs_Basic
-- name    : MetricVoting_Gibbs_Basic
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:07.239728+00:00
-- url     : https://prove2.me/theorems/da0c1d05-1927-5deb-b9ac-d621eac9fca3
-- title:
--   Finite Gibbs distributions with infinite energies
-- statement:
--   This file contains the generic finite-state construction used by the manuscript.
--   An energy is `ENNReal`-valued.  States of infinite energy receive raw weight zero;
--   finite-energy states receive weight `exp (-η E)`.  The construction assumes, as
--   an explicit theorem argument rather than an axiom, that at least one state has
--   finite energy.

import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite Gibbs distributions with infinite energies

This file contains the generic finite-state construction used by the manuscript.
An energy is `ENNReal`-valued.  States of infinite energy receive raw weight zero;
finite-energy states receive weight `exp (-η E)`.  The construction assumes, as
an explicit theorem argument rather than an axiom, that at least one state has
finite energy.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal

noncomputable section

variable {Ω : Type*}

/-- The unnormalised Gibbs weight, with the convention `exp (-η * ∞) = 0`. -/
def rawWeight (η : ℝ) (E : Ω → ENNReal) (ω : Ω) : ENNReal :=
  if E ω = ⊤ then 0 else ENNReal.ofReal (Real.exp (-η * (E ω).toReal))

@[simp]
theorem rawWeight_of_infinite (η : ℝ) (E : Ω → ENNReal) (ω : Ω)
    (hω : E ω = ⊤) : rawWeight η E ω = 0 := by
  simp [rawWeight, hω]

theorem rawWeight_of_finite (η : ℝ) (E : Ω → ENNReal) (ω : Ω)
    (hω : E ω ≠ ⊤) :
    rawWeight η E ω = ENNReal.ofReal (Real.exp (-η * (E ω).toReal)) := by
  simp [rawWeight, hω]

theorem rawWeight_ne_top (η : ℝ) (E : Ω → ENNReal) (ω : Ω) :
    rawWeight η E ω ≠ ⊤ := by
  by_cases hω : E ω = ⊤
  · simp [rawWeight, hω]
  · simp [rawWeight, hω]

theorem rawWeight_pos (η : ℝ) (E : Ω → ENNReal) (ω : Ω)
    (hω : E ω ≠ ⊤) : 0 < rawWeight η E ω := by
  rw [rawWeight_of_finite η E ω hω]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

section Fintype

variable [Fintype Ω]

/-- The finite partition function before normalisation. -/
def partition (η : ℝ) (E : Ω → ENNReal) : ENNReal :=
  ∑ ω : Ω, rawWeight η E ω

theorem partition_ne_top (η : ℝ) (E : Ω → ENNReal) :
    partition η E ≠ ⊤ := by
  rw [partition, ENNReal.sum_ne_top]
  intro ω _
  exact rawWeight_ne_top η E ω

theorem partition_pos (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) : 0 < partition η E := by
  obtain ⟨ω, hω⟩ := hfinite
  exact lt_of_lt_of_le (rawWeight_pos η E ω hω)
    (Finset.single_le_sum (s := Finset.univ) (f := rawWeight η E)
      (fun _ _ ↦ zero_le) (Finset.mem_univ ω))

theorem tsum_rawWeight_eq_partition (η : ℝ) (E : Ω → ENNReal) :
    ∑' ω, rawWeight η E ω = partition η E := by
  simp [partition]

theorem tsum_rawWeight_ne_zero (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) : ∑' ω, rawWeight η E ω ≠ 0 := by
  rw [tsum_rawWeight_eq_partition]
  exact ne_of_gt (partition_pos η E hfinite)

theorem tsum_rawWeight_ne_top (η : ℝ) (E : Ω → ENNReal) :
    ∑' ω, rawWeight η E ω ≠ ⊤ := by
  rw [tsum_rawWeight_eq_partition]
  exact partition_ne_top η E

/-- The Gibbs probability mass function associated with a finite energy landscape. -/
def distribution (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) : PMF Ω :=
  PMF.normalize (rawWeight η E)
    (tsum_rawWeight_ne_zero η E hfinite)
    (tsum_rawWeight_ne_top η E)

@[simp]
theorem distribution_apply (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) :
    distribution η E hfinite ω = rawWeight η E ω * (partition η E)⁻¹ := by
  change rawWeight η E ω * (∑' x, rawWeight η E x)⁻¹ =
    rawWeight η E ω * (partition η E)⁻¹
  rw [tsum_rawWeight_eq_partition]

@[simp]
theorem distribution_apply_of_infinite (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) (hω : E ω = ⊤) :
    distribution η E hfinite ω = 0 := by
  simp [distribution_apply, rawWeight_of_infinite η E ω hω]

theorem distribution_apply_pos_of_finite (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) (hω : E ω ≠ ⊤) :
    0 < distribution η E hfinite ω := by
  rw [distribution_apply, ENNReal.mul_pos_iff]
  exact ⟨rawWeight_pos η E ω hω, ENNReal.inv_pos.mpr (partition_ne_top η E)⟩

theorem mem_support_distribution_iff (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) :
    ω ∈ (distribution η E hfinite).support ↔ E ω ≠ ⊤ := by
  unfold distribution
  rw [PMF.mem_support_normalize_iff]
  constructor
  · intro hweight htop
    exact hweight (rawWeight_of_infinite η E ω htop)
  · intro hω
    exact ne_of_gt (rawWeight_pos η E ω hω)

end Fintype

end

end MetricVoting.Gibbs


