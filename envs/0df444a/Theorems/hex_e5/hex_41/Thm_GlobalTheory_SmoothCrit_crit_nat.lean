-- Prove2me | Theorems.hex_e5.hex_41.Thm_GlobalTheory_SmoothCrit_crit_nat
-- name    : GlobalTheory.SmoothCrit.crit_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:58:49.93996+00:00
-- url     : https://prove2.me/theorems/e54142e9-a6d6-50cd-9989-3d12f26b2209
-- title:
--   Smooth Crit: crit nat
-- statement:
--   The Smooth Crit construction uses the crit nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVectorsOfLieClosedFamily.lean#L109-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SmoothVectorsOfLieClosedFamily.lean#L109-L155

import Mathlib
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_d4.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JacobianCommutation_PCkPartials
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmoothVectorsOfLieClosedFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothCrit
open GlobalTheory.UnitarySmVec GlobalTheory.HolDict
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {Hm : Matrix (Fin n) (Fin n) ℂ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {ι : Type} {v : ι → H} {δ : Matrix (Fin n) (Fin n) ℂ → ι → ι}

theorem GlobalTheory.SmoothCrit.crit_nat (hu : IsUnit Hm.det) (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.QuantumDeterminants.UH Hm) σ)
    (ha : ∀ i X Y, v (δ (X + Y) i) = v (δ X i) + v (δ Y i))
    (hs : ∀ i (c : ℝ) X, v (δ ((c : ℂ) • X) i) = (c : ℂ) • v (δ X i))
    (hd : ∀ X, Xᴴ * Hm + Hm * X = 0 → ∀ i, HasDerivAt (fun t : ℝ => σ (NormedSpace.exp (t • X)) (v i)) (v (δ X i)) 0)
    {k : ℕ} (Xs : Fin k → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ j, Xs j ∈ lieH Hm) (N : ℕ) :
    ∀ i, ContDiff ℝ N fun t => σ (pr Xs t) (v i) := by sorry
