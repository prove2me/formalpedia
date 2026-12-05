-- Prove2me | solution 1 for Nonadditivity.BellReadout.holevo_ge_flagged_additive
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:08:10.922063+00:00
-- url     : https://prove2.me/submissions/976416f6-a566-4338-ae91-2c3bd242bf01

import Definitions.hex_e8.hex_2d.Def_Nonadditivity_EntropyProducts
import Definitions.hex_c2.hex_eb.Def_CapacityGap_BellReadout
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-!
# Tensor products of actual quantum density matrices

This file constructs the Kronecker product of two PSD trace-one complex
matrices and proves von Neumann entropy additivity. No entropy law or
eigenvalue formula is postulated: the proof uses unitary diagonalization,
characteristic-polynomial root multisets, and the logarithm product identity.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section






















/-! ## Rectangular Gram matrices and pure-state reductions -/













end

end Nonadditivity.Entropy

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/

noncomputable section

open scoped Matrix BigOperators Kronecker

namespace Nonadditivity.BellReadout

open Entropy Channels StateEnsembles







private theorem flagged_entropy {F G : Type*} [Fintype F] [Fintype G]
    (q : F → ℝ) (noise : F → G → ℝ) (hn : ∀ f, ∑ y, noise f y = 1) :
    shannon (fun x : F × G => q x.1 * noise x.1 x.2) =
      shannon q + ∑ f, q f * shannon (noise f) := by
  simp only [shannon, Fintype.sum_prod_type, mul_log_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hn, mul_one, mul_neg, Finset.sum_neg_distrib, neg_add_rev]
  ac_rfl

private theorem shannon_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → ℝ) :
    shannon (fun a => p (e a)) = shannon p :=
  congrArg Neg.neg (Equiv.sum_comp e (fun b => p b * Real.log (p b)))

variable {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]



section DisplacementNoise

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]







end DisplacementNoise


section Masks

variable {m p h : ℕ} [NeZero p]









end Masks

end Nonadditivity.BellReadout

end

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/



open scoped Matrix BigOperators Kronecker

open Nonadditivity
open Nonadditivity.BellReadout

open Entropy Channels StateEnsembles











variable {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]

theorem solution
    (T : KrausChannel d (F × G) K) (input : G → DensityMatrix d)
    (U : unitary (Matrix (F × G) (F × G) ℂ))
    (q : F → ℝ) (noise : F → G → ℝ) (hq : ∑ f, q f = 1)
    (hn : ∀ f, ∑ y, noise f y = 1)
    (hout : ∀ a, (T.output (input a)).matrix =
      (U : Matrix _ _ ℂ) * Matrix.diagonal (fun x : F × G =>
        ((q x.1 * noise x.1 (x.2-a) : ℝ) : ℂ)) * (star U : Matrix _ _ ℂ)) :
    Real.log (Fintype.card G) - ∑ f, q f * shannon (noise f) ≤ T.holevo := by
  classical
  let e := (Fintype.equivFin G).symm
  let r : ℝ := (Fintype.card G : ℝ)⁻¹
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnorm : ∑ _a : Fin (Fintype.card G), r = 1 := by simp [r, hc]
  let E : Ensemble T.outputs := {
    size := Fintype.card G
    weight := fun _ => r
    weight_nonneg := fun _ => by dsimp [r]; positivity
    weight_sum := hnorm
    state := fun i => T.output (input (e i))
    state_mem := fun i => ⟨input (e i), rfl⟩ }
  have hshiftSum (f : F) (a : G) : ∑ y, noise f (y-a) = 1 := by
    simpa only [sub_eq_add_neg] using
      (Equiv.sum_comp (Equiv.addRight (-a)) (noise f)).trans (hn f)
  have hsingle (i : Fin (Fintype.card G)) : (E.state i).vonNeumann =
      shannon q + ∑ f, q f * shannon (noise f) := by
    rw [(E.state i).entropy_eq_shannon_of_diagonalization _ U (hout (e i))]
    rw [flagged_entropy q (fun f y => noise f (y - e i)) (fun f => hshiftSum f _)]
    congr 1
    exact Finset.sum_congr rfl fun f _ => congrArg (q f * ·)
      (by simpa only [sub_eq_add_neg] using
        shannon_equiv (Equiv.addRight (-(e i))) (noise f))
  have hflatten (x : F × G) :
      ∑ i : Fin (Fintype.card G), r * (q x.1 * noise x.1 (x.2 - e i)) = q x.1 * r := by
    rw [Equiv.sum_comp e (fun a => r * (q x.1 * noise x.1 (x.2 - a)))]
    have hsub := Equiv.sum_comp (Equiv.subLeft x.2) (noise x.1)
    change (∑ i, noise x.1 (x.2-i)) = ∑ i, noise x.1 i at hsub
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsub, hn, mul_one, mul_comm]
  have hmean : E.average.matrix = (U : Matrix _ _ ℂ) *
      Matrix.diagonal (fun x : F × G => ((q x.1 * r : ℝ) : ℂ)) * (star U : Matrix _ _ ℂ) := by
    have hdiag : (∑ i : Fin (Fintype.card G), (r : ℂ) • Matrix.diagonal
        (fun x : F × G => ((q x.1 * noise x.1 (x.2-e i) : ℝ) : ℂ))) =
        Matrix.diagonal (fun x : F × G => ((q x.1 * r : ℝ) : ℂ)) := by
      ext x y : 1
      by_cases h : x = y
      · subst y
        simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_sum] using congrArg Complex.ofReal (hflatten x)
      · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h]
    change ∑ i : Fin (Fintype.card G), (r : ℂ) • (T.output (input (e i))).matrix = _
    simp_rw [hout]
    rw [← hdiag, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hru : ∑ _y : G, r = 1 := by simp [r, hc]
  have hHr : shannon (fun _ : G => r) = Real.log (Fintype.card G) := by
    simp [shannon, r, Real.log_inv, hc]
  have havg : E.average.vonNeumann = shannon q + Real.log (Fintype.card G) := by
    rw [E.average.entropy_eq_shannon_of_diagonalization _ U hmean,
      flagged_entropy q (fun _ _ => r) (fun _ => hru)]
    simp_rw [hHr]
    rw [← Finset.sum_mul, hq, one_mul]
  have hi : E.information = Real.log (Fintype.card G) - ∑ f, q f * shannon (noise f) := by
    unfold Ensemble.information
    rw [havg]
    simp_rw [hsingle]
    rw [← Finset.sum_mul, E.weight_sum, one_mul]
    ring
  rw [← hi]
  exact le_csSup (information_bddAbove T.outputs) ⟨E, rfl⟩
