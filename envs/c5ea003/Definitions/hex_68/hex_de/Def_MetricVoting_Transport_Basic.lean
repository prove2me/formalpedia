-- Prove2me | Definitions.hex_68.hex_de.Def_MetricVoting_Transport_Basic
-- name    : MetricVoting_Transport_Basic
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:22:21.02649+00:00
-- url     : https://prove2.me/theorems/68ded0aa-d691-54c5-9b7e-04d60fce732e
-- title:
--   Finite couplings and Earth mover distance
-- statement:
--   This module develops the finite transport layer used by the metric-voting
--   formalization.  Lotteries are `PMF`s, while a coupling is a joint `PMF` with
--   the prescribed two finite marginals.  Transport costs and `emd` are
--   real-valued; the latter is the infimum over all feasible couplings.

import Mathlib

/-!
# Finite couplings and Earth mover distance

This module develops the finite transport layer used by the metric-voting
formalization.  Lotteries are `PMF`s, while a coupling is a joint `PMF` with
the prescribed two finite marginals.  Transport costs and `emd` are
real-valued; the latter is the infimum over all feasible couplings.
-/

set_option autoImplicit false

namespace MetricVoting.Transport

open scoped BigOperators ENNReal Classical

noncomputable section

variable {A B C : Type*}

/-- The real probability mass associated with a point of a `PMF`. -/
def probabilityMass (p : PMF A) (a : A) : ℝ :=
  (p a).toReal

@[simp]
theorem probabilityMass_nonneg (p : PMF A) (a : A) :
    0 ≤ probabilityMass p a := by
  exact ENNReal.toReal_nonneg

theorem sum_apply_eq_one [Fintype A] (p : PMF A) :
    ∑ a : A, p a = 1 := by
  simpa only [tsum_fintype] using p.tsum_coe

theorem sum_probabilityMass_eq_one [Fintype A] (p : PMF A) :
    ∑ a : A, probabilityMass p a = 1 := by
  unfold probabilityMass
  calc
    ∑ a : A, (p a).toReal = (∑ a : A, p a).toReal :=
      (ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)).symm
    _ = 1 := by simp [sum_apply_eq_one]

/-- A finite coupling, represented by a joint probability mass function and
its two marginal identities. -/
structure Coupling [Fintype A] [Fintype B] (p : PMF A) (q : PMF B) where
  joint : PMF (A × B)
  fst_marginal : ∀ a, ∑ b : B, joint (a, b) = p a
  snd_marginal : ∀ b, ∑ a : A, joint (a, b) = q b

namespace Coupling

variable [Fintype A] [Fintype B]
variable {p : PMF A} {q : PMF B}

theorem joint_sum_eq_one (c : Coupling p q) :
    ∑ z : A × B, c.joint z = 1 :=
  sum_apply_eq_one c.joint

theorem joint_apply_ne_top (c : Coupling p q) (z : A × B) :
    c.joint z ≠ ⊤ :=
  c.joint.apply_ne_top z

/-- The product joint distribution. -/
def independentJoint (p : PMF A) (q : PMF B) : PMF (A × B) :=
  PMF.ofFintype (fun z ↦ p z.1 * q z.2) (by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp [sum_apply_eq_one])

@[simp]
theorem independentJoint_apply (p : PMF A) (q : PMF B) (a : A) (b : B) :
    independentJoint p q (a, b) = p a * q b :=
  rfl

/-- Independent sampling gives a coupling of any two finite `PMF`s. -/
def independent (p : PMF A) (q : PMF B) : Coupling p q where
  joint := independentJoint p q
  fst_marginal a := by
    simp [independentJoint, ← Finset.mul_sum, sum_apply_eq_one]
  snd_marginal b := by
    simp [independentJoint, ← Finset.sum_mul, sum_apply_eq_one]

/-- The joint distribution supported on the diagonal. -/
def diagonalJoint (p : PMF A) : PMF (A × A) :=
  PMF.ofFintype (fun z ↦ if z.1 = z.2 then p z.1 else 0) (by
    rw [Fintype.sum_prod_type]
    simp [sum_apply_eq_one])

@[simp]
theorem diagonalJoint_apply (p : PMF A) (a b : A) :
    diagonalJoint p (a, b) = if a = b then p a else 0 :=
  rfl

/-- Every finite `PMF` admits its diagonal self-coupling. -/
def diagonal (p : PMF A) : Coupling p p where
  joint := diagonalJoint p
  fst_marginal a := by
    simp [diagonalJoint]
  snd_marginal b := by
    simp [diagonalJoint]

/-- Swap the coordinates of a finite joint distribution. -/
def transposeJoint (r : PMF (A × B)) : PMF (B × A) :=
  PMF.ofFintype (fun z ↦ r (z.2, z.1)) (by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using sum_apply_eq_one r)

@[simp]
theorem transposeJoint_apply (r : PMF (A × B)) (b : B) (a : A) :
    transposeJoint r (b, a) = r (a, b) :=
  rfl

/-- Swapping the coordinates reverses a coupling. -/
def transpose (c : Coupling p q) : Coupling q p where
  joint := transposeJoint c.joint
  fst_marginal b := by
    simpa [transposeJoint] using c.snd_marginal b
  snd_marginal a := by
    simpa [transposeJoint] using c.fst_marginal a

end Coupling

section Cost

variable [Fintype A] [Fintype B]
variable {p : PMF A} {q : PMF B}

/-- Cost of a finite coupling for a real-valued ground cost. -/
def transportCost (cost : A → B → ℝ) (c : Coupling p q) : ℝ :=
  ∑ a : A, ∑ b : B, probabilityMass c.joint (a, b) * cost a b

theorem transportCost_nonneg {cost : A → B → ℝ}
    (hcost : ∀ a b, 0 ≤ cost a b) (c : Coupling p q) :
    0 ≤ transportCost cost c := by
  unfold transportCost
  exact Finset.sum_nonneg (fun a _ ↦
    Finset.sum_nonneg (fun b _ ↦
      mul_nonneg (probabilityMass_nonneg c.joint (a, b)) (hcost a b)))

theorem transportCost_transpose (cost : A → B → ℝ) (c : Coupling p q) :
    transportCost (fun b a ↦ cost a b) c.transpose = transportCost cost c := by
  simp only [transportCost, probabilityMass, Coupling.transpose,
    Coupling.transposeJoint_apply]
  exact Finset.sum_comm

theorem transportCost_transpose_dist [PseudoMetricSpace A]
    {p q : PMF A} (c : Coupling p q) :
    transportCost dist c.transpose = transportCost dist c := by
  simpa only [dist_comm] using (transportCost_transpose (cost := dist) c)

end Cost

section EMD

variable [Fintype A] [PseudoMetricSpace A]

/-- The set of costs of feasible couplings between two finite lotteries. -/
def feasibleCosts (p q : PMF A) : Set ℝ :=
  {x | ∃ c : Coupling p q, transportCost dist c = x}

/-- Finite 1-Wasserstein / earth mover distance. -/
def emd (p q : PMF A) : ℝ :=
  sInf (feasibleCosts p q)

theorem feasibleCosts_nonempty (p q : PMF A) :
    (feasibleCosts p q).Nonempty := by
  refine ⟨transportCost dist (Coupling.independent p q), ?_⟩
  exact ⟨Coupling.independent p q, rfl⟩

theorem feasibleCosts_bddBelow (p q : PMF A) :
    BddBelow (feasibleCosts p q) := by
  refine ⟨0, ?_⟩
  rintro x ⟨c, rfl⟩
  exact transportCost_nonneg (fun a b ↦ dist_nonneg) c

theorem emd_le_transportCost (p q : PMF A) (c : Coupling p q) :
    emd p q ≤ transportCost dist c := by
  exact csInf_le (feasibleCosts_bddBelow p q) ⟨c, rfl⟩

theorem emd_nonneg (p q : PMF A) : 0 ≤ emd p q := by
  apply le_csInf (feasibleCosts_nonempty p q)
  rintro x ⟨c, rfl⟩
  exact transportCost_nonneg (fun a b ↦ dist_nonneg) c

/-! ## Attainment of the finite transport optimum -/

/-- The real mass vector of a finite coupling, viewed as a point of the
standard simplex. -/
private def couplingSimplex {p q : PMF A} (c : Coupling p q) :
    stdSimplex ℝ (A × A) :=
  ⟨fun z ↦ probabilityMass c.joint z,
    ⟨fun z ↦ probabilityMass_nonneg c.joint z,
      sum_probabilityMass_eq_one c.joint⟩⟩

/-- The two real marginal equations inside the standard simplex. -/
private def feasibleSimplexes (p q : PMF A) :
    Set (stdSimplex ℝ (A × A)) :=
  {w | (∀ a, ∑ b : A, w (a, b) = probabilityMass p a) ∧
    ∀ b, ∑ a : A, w (a, b) = probabilityMass q b}

omit [PseudoMetricSpace A] in
private theorem couplingSimplex_mem_feasibleSimplexes {p q : PMF A}
    (c : Coupling p q) : couplingSimplex c ∈ feasibleSimplexes p q := by
  constructor
  · intro a
    have h := congrArg ENNReal.toReal (c.fst_marginal a)
    rw [ENNReal.toReal_sum (fun b _ ↦ c.joint.apply_ne_top (a, b))] at h
    exact h
  · intro b
    have h := congrArg ENNReal.toReal (c.snd_marginal b)
    rw [ENNReal.toReal_sum (fun a _ ↦ c.joint.apply_ne_top (a, b))] at h
    exact h

omit [PseudoMetricSpace A] in
private theorem isClosed_feasibleSimplexes (p q : PMF A) :
    IsClosed (feasibleSimplexes p q) := by
  have hcoord (z : A × A) :
      Continuous (fun w : stdSimplex ℝ (A × A) ↦ w z) := by
    exact (continuous_apply z).comp continuous_subtype_val
  unfold feasibleSimplexes
  apply IsClosed.inter
  · have h : IsClosed
        {w : stdSimplex ℝ (A × A) |
          (fun a ↦ ∑ b : A, w (a, b)) =
            fun a ↦ probabilityMass p a} := by
      exact isClosed_eq
        (continuous_pi (fun a ↦
          continuous_finsetSum Finset.univ (fun b _ ↦ hcoord (a, b))))
        continuous_const
    simpa only [funext_iff] using h
  · have h : IsClosed
        {w : stdSimplex ℝ (A × A) |
          (fun b ↦ ∑ a : A, w (a, b)) =
            fun b ↦ probabilityMass q b} := by
      exact isClosed_eq
        (continuous_pi (fun b ↦
          continuous_finsetSum Finset.univ (fun a _ ↦ hcoord (a, b))))
        continuous_const
    simpa only [funext_iff] using h

omit [PseudoMetricSpace A] in
private theorem isCompact_feasibleSimplexes (p q : PMF A) :
    IsCompact (feasibleSimplexes p q) := by
  simpa using isCompact_univ.inter_right (isClosed_feasibleSimplexes p q)

omit [PseudoMetricSpace A] in
private theorem feasibleSimplexes_nonempty (p q : PMF A) :
    (feasibleSimplexes p q).Nonempty := by
  exact ⟨couplingSimplex (Coupling.independent p q),
    couplingSimplex_mem_feasibleSimplexes (Coupling.independent p q)⟩

/-- The transport objective, expressed on the real standard simplex. -/
private def simplexTransportCost (w : stdSimplex ℝ (A × A)) : ℝ :=
  ∑ a : A, ∑ b : A, w (a, b) * dist a b

private theorem continuous_simplexTransportCost :
    Continuous (simplexTransportCost (A := A)) := by
  unfold simplexTransportCost
  exact continuous_finsetSum _ (fun a _ ↦
    continuous_finsetSum _ (fun b _ ↦
      ((continuous_apply (a, b)).comp continuous_subtype_val).mul continuous_const))

private theorem simplexTransportCost_couplingSimplex {p q : PMF A}
    (c : Coupling p q) :
    simplexTransportCost (couplingSimplex c) = transportCost dist c :=
  rfl

/-- Convert a feasible real simplex point back to a finite coupling. -/
private def feasibleSimplexCoupling {p q : PMF A}
    (w : feasibleSimplexes p q) : Coupling p q where
  joint := PMF.ofFintype (fun z ↦ ENNReal.ofReal (w.1 z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [stdSimplex.sum_eq_one]
      simp
    · intro z _
      exact stdSimplex.zero_le w.1 z)
  fst_marginal a := by
    simp only [PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [w.2.1 a]
      exact ENNReal.ofReal_toReal (p.apply_ne_top a)
    · intro b _
      exact stdSimplex.zero_le w.1 (a, b)
  snd_marginal b := by
    simp only [PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [w.2.2 b]
      exact ENNReal.ofReal_toReal (q.apply_ne_top b)
    · intro a _
      exact stdSimplex.zero_le w.1 (a, b)

private theorem transportCost_feasibleSimplexCoupling {p q : PMF A}
    (w : feasibleSimplexes p q) :
    transportCost dist (feasibleSimplexCoupling w) = simplexTransportCost w.1 := by
  unfold transportCost simplexTransportCost probabilityMass feasibleSimplexCoupling
  simp only [PMF.ofFintype_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [ENNReal.toReal_ofReal (stdSimplex.zero_le w.1 (a, b))]

/-- On finite spaces, the infimum in `emd` is attained by a coupling. -/
theorem exists_optimalCoupling (p q : PMF A) :
    ∃ c : Coupling p q, transportCost dist c = emd p q := by
  obtain ⟨w, hw, hmin⟩ :=
    (isCompact_feasibleSimplexes p q).exists_isMinOn
      (feasibleSimplexes_nonempty p q)
      continuous_simplexTransportCost.continuousOn
  let ws : feasibleSimplexes p q := ⟨w, hw⟩
  let c : Coupling p q := feasibleSimplexCoupling ws
  refine ⟨c, le_antisymm ?_ (emd_le_transportCost p q c)⟩
  apply le_csInf (feasibleCosts_nonempty p q)
  rintro x ⟨c', rfl⟩
  calc
    transportCost dist c = simplexTransportCost w := by
      exact transportCost_feasibleSimplexCoupling ws
    _ ≤ simplexTransportCost (couplingSimplex c') :=
      hmin (couplingSimplex_mem_feasibleSimplexes c')
    _ = transportCost dist c' := simplexTransportCost_couplingSimplex c'

@[simp]
theorem transportCost_diagonal (p : PMF A) :
    transportCost dist (Coupling.diagonal p) = 0 := by
  unfold transportCost
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hab : a = b
  · subst b
    simp
  · simp [Coupling.diagonal, Coupling.diagonalJoint, probabilityMass, hab]

@[simp]
theorem emd_self (p : PMF A) : emd p p = 0 := by
  apply le_antisymm
  · simpa using emd_le_transportCost p p (Coupling.diagonal p)
  · exact emd_nonneg p p

theorem emd_le_independent (p q : PMF A) :
    emd p q ≤ transportCost dist (Coupling.independent p q) :=
  emd_le_transportCost p q (Coupling.independent p q)

theorem emd_symm (p q : PMF A) : emd p q = emd q p := by
  apply le_antisymm
  · apply le_csInf (feasibleCosts_nonempty q p)
    rintro x ⟨c, rfl⟩
    calc
      emd p q ≤ transportCost dist c.transpose :=
        emd_le_transportCost p q c.transpose
      _ = transportCost dist c := transportCost_transpose_dist c
  · apply le_csInf (feasibleCosts_nonempty p q)
    rintro x ⟨c, rfl⟩
    calc
      emd q p ≤ transportCost dist c.transpose :=
        emd_le_transportCost q p c.transpose
      _ = transportCost dist c := transportCost_transpose_dist c

end EMD

end

end MetricVoting.Transport


