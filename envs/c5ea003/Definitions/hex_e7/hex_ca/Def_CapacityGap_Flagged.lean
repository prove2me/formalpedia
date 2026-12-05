-- Prove2me | Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
-- name    : CapacityGap_Flagged
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:22:24.391263+00:00
-- url     : https://prove2.me/theorems/e7ca2c55-4008-54c9-bf6d-04a0c5753ddb
-- title:
--   Flagged random-unitary channels and their action on Bell amplitudes
-- statement:
--   A Kraus outcome carries a classical label in an orthogonal output register. This construction specifies the entries of a flagged random-unitary channel, the channel for independent coordinate choices, and the action of displacements on the matrix entries of a Bell vector.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Flagged.lean

import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Classical flags for random-unitary Kraus channels

When a Kraus outcome is sampled, the channel stores its reported label in an
orthogonal output register. Different outcomes may carry the same label. -/

noncomputable section

open scoped Matrix BigOperators Kronecker ComplexConjugate

namespace Nonadditivity.Flagged

open Channels

variable {d F K : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F] [Fintype K]

/-- Attach an orthogonal classical label to each Kraus amplitude. -/
def attach (T : KrausChannel d d K) (flag : K → F) : KrausChannel d (F × d) K where
  kraus k := (selector (ι := d) (flag k))ᴴ * T.kraus k
  complete := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      ∑ k, (T.kraus k)ᴴ * selector (ι := d) (flag k) * ((selector (ι := d) (flag k))ᴴ * T.kraus k) =
          ∑ k, (T.kraus k)ᴴ * (selector (ι := d) (flag k) * (selector (ι := d) (flag k))ᴴ) * T.kraus k := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by simpa [selector_mul_adjoint] using T.complete

omit [Fintype F] in
 theorem attach_entry (A : Matrix d d ℂ) (z a b : F) (i j : d) :
    ((selector (ι := d) z)ᴴ * A * selector (ι := d) z) (a, i) (b, j) =
      if z = a ∧ z = b then A i j else 0 := by
  classical
  by_cases ha : z = a <;> by_cases hb : z = b <;> subst_vars <;>
    simp_all [Matrix.mul_apply, Matrix.conjTranspose_apply, selector, Prod.mk.injEq,
      eq_comm]

/-- The random-unitary channel with its classical outcome flag. -/
def channel (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) : KrausChannel d (F × d) K :=
  attach (KrausChannel.randomUnitary p hp hs U) flag

/-- Diagonal flag blocks contain their weighted conjugates. Off-diagonal flag
blocks vanish. -/
theorem channel_entry (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F)
    (X : Matrix d d ℂ) (a b : F) (i j : d) :
    ((channel p hp hs U flag).map X) (a,i) (b,j) =
      if a = b then ∑ k, if flag k = a then
        (p k : ℂ) * ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ) i j else 0 else 0 := by
  let T := KrausChannel.randomUnitary p hp hs U
  have hmap : (channel p hp hs U flag).map X =
      ∑ k, (selector (ι := d) (flag k))ᴴ * (T.kraus k * X * (T.kraus k)ᴴ) * selector (ι := d) (flag k) := by
    simp only [channel, attach, KrausChannel.map, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, T]
  have hterm (k : K) : T.kraus k * X * (T.kraus k)ᴴ =
      (p k : ℂ) • ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ) := by
    simp only [T, KrausChannel.randomUnitary, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
  rw [hmap, Matrix.sum_apply]
  simp_rw [Nonadditivity.Flagged.attach_entry, hterm, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = b
  · subst b
    simp
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (fun hz => h (hz.1.symm.trans hz.2))





/-- The entries of a matrix, read as amplitudes of a vector on two copies.
Applying this map to `U` gives `(U ⊗ I) Φ` for unnormalized `Φ`. -/
def bellAmplitude (A : Matrix d d ℂ) : d × d → ℂ := fun ij => A ij.1 ij.2

omit [DecidableEq d] in
/-- Local unitary displacements transform a Bell amplitude by left and right
matrix multiplication. This identity also holds for arbitrary linear maps. -/
theorem bell_displacement (Y Z A : Matrix d d ℂ) :
    (Y ⊗ₖ (Z.map (starRingEnd ℂ))) *ᵥ bellAmplitude A =
      bellAmplitude (Y * A * Zᴴ) := by
  ext ⟨i,j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.map_apply, bellAmplitude, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change Y i l * star (Z j k) * A l k = Y i l * A l k * star (Z j k)
  ring



omit [DecidableEq d] in
/-- Bell amplitudes have exactly the trace inner products of their matrix
labels. Weyl trace orthogonality thus gives orthogonal Bell outputs. -/
theorem bell_overlap (A B : Matrix d d ℂ) :
    (∑ x, star (bellAmplitude A x) * bellAmplitude B x) = (Aᴴ * B).trace := by
  simp only [Fintype.sum_prod_type, bellAmplitude, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

omit [DecidableEq d] in
/-- In a Weyl family with projective addition and adjoint symmetry, the
displaced Bell label is `a + y - z`. The explicit multiplier records the two
phases in the projective Weyl product. -/
theorem weyl_bell_displacement {G : Type*} [AddCommGroup G]
    (W : G → Matrix d d ℂ) (phase : G → G → ℂ)
    (hadd : ∀ u v, W u * W v = phase u v • W (u + v))
    (hadj : ∀ u, (W u)ᴴ = W (-u)) (a y z : G) :
    ((W y) ⊗ₖ ((W z).map (starRingEnd ℂ))) *ᵥ bellAmplitude (W a) =
      (phase y a * phase (y + a) (-z)) • bellAmplitude (W (a + y - z)) := by
  rw [bell_displacement, hadj, hadd, Matrix.smul_mul, hadd, smul_smul]
  rw [add_comm a y, sub_eq_add_neg]
  rfl


section Manuscript

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent coordinate sampling, followed by the unitary specified by the
sampled word. Only the reported coordinate labels enter the classical output. -/
def independentChannel {A : Type*} (p : K → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hs : ∑ k, p k = 1) (report : K → F) (displacement : K → A)
    (U : (ι → A) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → F) × d) (ι → K) :=
  channel (fun x => ∏ i, p (x i))
    (fun x => Finset.prod_nonneg (fun i _ => hp (x i)))
    (by rw [← Fintype.prod_sum]; simp [hs])
    (fun x => U (displacement ∘ x)) (fun x => report ∘ x)

/-- The first displacement channel. Each site reports a Bernoulli mask bit.
A retained site has zero displacement. At all other sites a uniform symbol
is used. The auxiliary symbol drawn at retained sites is discarded. -/
def maskChannel {p : ℕ} [NeZero p] (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → Bool) × d) (ι → Bool × ZMod p) :=
  independentChannel
    (fun k : Bool × ZMod p => (if k.1 then r else 1-r) / (p : ℝ))
    (fun k => div_nonneg (by split <;> linarith) (Nat.cast_nonneg _))
    (by
      have h : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
      simp [Fintype.sum_prod_type, ZMod.card, h, div_eq_mul_inv, mul_left_comm]
      field_simp
      ring)
    Prod.fst (fun k => if k.1 then 0 else k.2) U









end Manuscript

end Nonadditivity.Flagged


