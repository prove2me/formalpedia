-- Prove2me | solution 1 for Nonadditivity.SMUniformRows.freshRow_transcripts
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:26:52.901038+00:00
-- url     : https://prove2.me/submissions/53dbf63e-e99b-4559-9a93-30354a2cdf85

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_39.hex_4f.Def_CapacityGap_SMRowTranscript
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}





private theorem tuples {Z : Type*} [Fintype Z] {ℓ : ℕ} (u : (Fin (ℓ+1) → Z) → ℝ) :
    (∑ r,u r) = ∑ i,∑ t : Fin ℓ → Z,u (Fin.cons i t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (ℓ+1) => Z)).sum_comp u,Fintype.sum_prod_type]
  rfl



end Nonadditivity.SMUniformRows

end

open Nonadditivity
open Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

theorem solution (f : Fin q → X → Y) (ℓ : ℕ) (u : Finset X → ℝ) (s : Finset X) :
    (freshRow f ^ ℓ) u s =
      (∑ r : Fin ℓ → Fin q,∑ a : Fin ℓ → Y,u (transcriptFiber f s r a)) / (q:ℝ)^ℓ := by
  induction ℓ generalizing s with
  | zero => simp [transcriptFiber]
  | succ ℓ ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (∑ i,∑ y,(freshRow f ^ ℓ) u (cell s (f i) y)) / q = _
    simp_rw [ih]
    have fiber (i) (r : Fin ℓ → Fin q) (y) (a : Fin ℓ → Y) :
        transcriptFiber f s (Fin.cons i r) (Fin.cons y a) =
          transcriptFiber f (cell s (f i) y) r a := by
      ext x
      simp only [transcriptFiber,cell,mem_filter,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      tauto
    rw [tuples (fun r => ∑ a,u (transcriptFiber f s r a))]
    simp_rw [tuples (fun a => u (transcriptFiber f s (Fin.cons _ _) a)),fiber]
    simp only [← sum_div,div_div,pow_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=univ) (t:=univ)]
