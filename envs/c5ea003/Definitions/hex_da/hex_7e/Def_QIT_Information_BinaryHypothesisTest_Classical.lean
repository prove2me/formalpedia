-- Prove2me | Definitions.hex_da.hex_7e.Def_QIT_Information_BinaryHypothesisTest_Classical
-- name    : QIT_Information_BinaryHypothesisTest_Classical
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:59.566904+00:00
-- url     : https://prove2.me/theorems/da7e51e4-238d-52c5-8ba8-976595ff197a
-- title:
--   Binary hypothesis test spectral API: classical layer
-- statement:
--   This module contains the finite classical-distribution infrastructure, the
--   relative-entropy family, the classical binary model, and the common-support
--   variational proof for the classical Chernoff bound.  The API lives at
--   information layer L2 because its consumers (RenyiLimit and MutualInformationDPI)
--   are L2, while QIT/Classical is reserved for classical-state infrastructure.
--   These declarations were relocated from QIT/HypothesisTesting/ChernoffSupport.lean
--   as part of the L3-to-L2 layering cleanup.
--
--   A finite classical probability distribution. Support containment for finite classical distributions. One real KL summand, with the standard `0 log 0 = 0` convention on the first argument.  Unsupported positive mass is handled by the EReal wrapper below, not by this real-valued expression.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/BinaryHypothesisTest/Classical.lean

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Instances.EReal.Lemmas
import Definitions.hex_6e.hex_a3.Def_QIT_Core_Pure
import Definitions.hex_db.hex_62.Def_QIT_Core_POVMProbability

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Binary hypothesis test spectral API: classical layer

This module contains the finite classical-distribution infrastructure, the
relative-entropy family, the classical binary model, and the common-support
variational proof for the classical Chernoff bound.  The API lives at
information layer L2 because its consumers (RenyiLimit and MutualInformationDPI)
are L2, while QIT/Classical is reserved for classical-state infrastructure.
These declarations were relocated from QIT/HypothesisTesting/ChernoffSupport.lean
as part of the L3-to-L2 layering cleanup.
-/


namespace QIT

universe u v

noncomputable section

open scoped ComplexOrder MatrixOrder NNReal ENNReal Topology
open Filter Matrix Polynomial

namespace BinaryHypothesisTest

/-- A finite classical probability distribution. -/
structure ClassicalDistribution (α : Type u) [Fintype α] where
  prob : α → ℝ≥0
  sum_eq_one : ∑ x, prob x = 1

namespace ClassicalDistribution

variable {α : Type u} [Fintype α]

/-- Support containment for finite classical distributions. -/
def SupportedBy (r : ClassicalDistribution α) (p : α → ℝ≥0) : Prop :=
  ∀ x, r.prob x ≠ 0 → p x ≠ 0

@[simp]
theorem supportedBy_self (r : ClassicalDistribution α) :
    r.SupportedBy r.prob := by
  intro x hx
  exact hx










end ClassicalDistribution
/-- One real KL summand, with the standard `0 log 0 = 0` convention on the
first argument.  Unsupported positive mass is handled by the EReal wrapper
below, not by this real-valued expression. -/
def relativeEntropySummandReal {α : Type u} [Fintype α]
    (r p : ClassicalDistribution α) (x : α) : ℝ :=
  if r.prob x = 0 then
    0
  else
    (r.prob x : ℝ) * Real.log ((r.prob x : ℝ) / (p.prob x : ℝ))





@[simp]
theorem relativeEntropySummandReal_zero_mass {α : Type u} [Fintype α]
    (r p : ClassicalDistribution α) {x : α} (hx : r.prob x = 0) :
    relativeEntropySummandReal r p x = 0 := by
  simp [relativeEntropySummandReal, hx]










/-- A finite classical binary discrimination model with two probability vectors
on the same finite alphabet. -/
structure ClassicalBinaryModel (α : Type u) [Fintype α] where
  p : α → ℝ≥0
  q : α → ℝ≥0
  p_sum : ∑ x, p x = 1
  q_sum : ∑ x, q x = 1

namespace ClassicalBinaryModel

variable {α : Type u} [Fintype α]

/-- The `p` side as a finite classical distribution. -/
def pDistribution (M : ClassicalBinaryModel α) : ClassicalDistribution α :=
  { prob := M.p
    sum_eq_one := M.p_sum }

/-- The `q` side as a finite classical distribution. -/
def qDistribution (M : ClassicalBinaryModel α) : ClassicalDistribution α :=
  { prob := M.q
    sum_eq_one := M.q_sum }

@[simp]
theorem pDistribution_prob (M : ClassicalBinaryModel α) :
    M.pDistribution.prob = M.p := rfl

@[simp]
theorem qDistribution_prob (M : ClassicalBinaryModel α) :
    M.qDistribution.prob = M.q := rfl





/-- IID tensor power of a finite classical binary model. -/
def tensorPower (M : ClassicalBinaryModel α) : (n : Nat) → ClassicalBinaryModel (TensorPower α n)
  | 0 =>
      { p := fun _ => 1
        q := fun _ => 1
        p_sum := by
          change (∑ _x : PUnit, (1 : ℝ≥0)) = 1
          simp
        q_sum := by
          change (∑ _x : PUnit, (1 : ℝ≥0)) = 1
          simp }
  | n + 1 =>
      let Mn := M.tensorPower n
      { p := fun x => M.p x.1 * Mn.p x.2
        q := fun x => M.q x.1 * Mn.q x.2
        p_sum := by
          change (∑ x : Prod α (TensorPower α n), M.p x.1 * Mn.p x.2) = 1
          rw [Fintype.sum_prod_type]
          calc
            (∑ x : α, ∑ xs : TensorPower α n, M.p x * Mn.p xs)
                = ∑ x : α, M.p x * ∑ xs : TensorPower α n, Mn.p xs := by
                  simp [Finset.mul_sum]
            _ = ∑ x : α, M.p x := by simp [Mn.p_sum]
            _ = 1 := M.p_sum
        q_sum := by
          change (∑ x : Prod α (TensorPower α n), M.q x.1 * Mn.q x.2) = 1
          rw [Fintype.sum_prod_type]
          calc
            (∑ x : α, ∑ xs : TensorPower α n, M.q x * Mn.q xs)
                = ∑ x : α, M.q x * ∑ xs : TensorPower α n, Mn.q xs := by
                  simp [Finset.mul_sum]
            _ = ∑ x : α, M.q x := by simp [Mn.q_sum]
            _ = 1 := M.q_sum }

@[simp]
theorem tensorPower_zero_p (M : ClassicalBinaryModel α) (x : TensorPower α 0) :
    (M.tensorPower 0).p x = 1 := by
  cases x
  simp [tensorPower]

@[simp]
theorem tensorPower_zero_q (M : ClassicalBinaryModel α) (x : TensorPower α 0) :
    (M.tensorPower 0).q x = 1 := by
  cases x
  simp [tensorPower]

@[simp]
theorem tensorPower_succ_p (M : ClassicalBinaryModel α) (n : Nat)
    (x : α) (xs : TensorPower α n) :
    (M.tensorPower (n + 1)).p (x, xs) = M.p x * (M.tensorPower n).p xs := by
  simp [tensorPower]

@[simp]
theorem tensorPower_succ_q (M : ClassicalBinaryModel α) (n : Nat)
    (x : α) (xs : TensorPower α n) :
    (M.tensorPower (n + 1)).q (x, xs) = M.q x * (M.tensorPower n).q xs := by
  simp [tensorPower]

/-- Classical Petz/Chernoff coefficient `sum_x p_x^s q_x^(1-s)`. -/
def petzChernoffCoefficient (M : ClassicalBinaryModel α) (s : ℝ) : ℝ≥0 :=
  ∑ x, (M.p x) ^ s * (M.q x) ^ (1 - s)





/-- The unnormalized tilted Chernoff weight `p_x^s q_x^(1-s)`. -/
noncomputable def tiltedWeight (M : ClassicalBinaryModel α) (s : ℝ) (x : α) : ℝ≥0 :=
  M.p x ^ s * M.q x ^ (1 - s)



/-- The normalized tilted distribution associated with a nonzero Chernoff
coefficient. -/
noncomputable def tiltedDistribution (M : ClassicalBinaryModel α) (s : ℝ)
    (hZ : M.petzChernoffCoefficient s ≠ 0) : ClassicalDistribution α :=
  { prob := fun x => M.tiltedWeight s x / M.petzChernoffCoefficient s
    sum_eq_one := by
      rw [← Finset.sum_div]
      exact div_self hZ }

@[simp]
theorem tiltedDistribution_prob (M : ClassicalBinaryModel α) (s : ℝ)
    (hZ : M.petzChernoffCoefficient s ≠ 0) (x : α) :
    (M.tiltedDistribution s hZ).prob x =
      M.tiltedWeight s x / M.petzChernoffCoefficient s := rfl





/-- The finite common support of the two classical distributions.  The direct
classical Chernoff variational proof works on this support so all logarithms
and real powers have strictly positive bases. -/
noncomputable def commonSupport (M : ClassicalBinaryModel α) : Type u :=
  {x : α // M.p x ≠ 0 ∧ M.q x ≠ 0}

noncomputable instance commonSupportFintype
    (M : ClassicalBinaryModel α) : Fintype M.commonSupport := by
  unfold commonSupport
  infer_instance

/-- The common-support Chernoff partition function, using the repository's
orientation `p^s q^(1-s)` from `petzChernoffCoefficient`. -/
noncomputable def chernoffPartition (M : ClassicalBinaryModel α) (s : ℝ) : ℝ :=
  ∑ x : M.commonSupport,
    ((M.p x.1 : ℝ) ^ s) * ((M.q x.1 : ℝ) ^ (1 - s))

/-- Nonnegative-real version of the common-support Chernoff partition.  This is
used to normalize the tilted distribution without endpoint support artifacts
from the full alphabet. -/
noncomputable def chernoffPartitionNNReal (M : ClassicalBinaryModel α) (s : ℝ) : ℝ≥0 :=
  ∑ x : M.commonSupport, M.p x.1 ^ s * M.q x.1 ^ (1 - s)

@[simp]
theorem chernoffPartitionNNReal_coe (M : ClassicalBinaryModel α) (s : ℝ) :
    (M.chernoffPartitionNNReal s : ℝ) = M.chernoffPartition s := by
  simp [chernoffPartitionNNReal, chernoffPartition]

















/-- The tilted distribution supported on the common support, normalized by the
common-support partition. -/
noncomputable def commonSupportTiltedDistribution
    (M : ClassicalBinaryModel α) (s : ℝ)
    (hZ : M.chernoffPartitionNNReal s ≠ 0) : ClassicalDistribution α :=
  { prob := fun x =>
      if M.p x ≠ 0 ∧ M.q x ≠ 0 then
        M.p x ^ s * M.q x ^ (1 - s) / M.chernoffPartitionNNReal s
      else 0
    sum_eq_one := by
      classical
      rw [← Finset.sum_filter
        (s := Finset.univ)
        (p := fun x : α => M.p x ≠ 0 ∧ M.q x ≠ 0)
        (f := fun x : α => M.p x ^ s * M.q x ^ (1 - s) /
          M.chernoffPartitionNNReal s)]
      rw [← Finset.sum_div]
      have hsum :
          (∑ x with M.p x ≠ 0 ∧ M.q x ≠ 0,
            M.p x ^ s * M.q x ^ (1 - s)) = M.chernoffPartitionNNReal s := by
        unfold chernoffPartitionNNReal commonSupport
        exact Finset.sum_bij (fun x hx => ⟨x, by simpa using (Finset.mem_filter.mp hx).2⟩)
          (by intro x hx; simp)
          (by intro a _ b _ h; simpa using h)
          (by
            intro y _hy
            refine ⟨y.1, ?_, rfl⟩
            simp [y.2])
          (by intro x hx; rfl)
      rw [hsum]
      exact div_self hZ }

@[simp]
theorem commonSupportTiltedDistribution_prob
    (M : ClassicalBinaryModel α) (s : ℝ)
    (hZ : M.chernoffPartitionNNReal s ≠ 0) (x : α) :
    (M.commonSupportTiltedDistribution s hZ).prob x =
      if M.p x ≠ 0 ∧ M.q x ≠ 0 then
        M.p x ^ s * M.q x ^ (1 - s) / M.chernoffPartitionNNReal s
      else 0 := rfl

















































variable [DecidableEq α]










end ClassicalBinaryModel

end BinaryHypothesisTest

end

end QIT


