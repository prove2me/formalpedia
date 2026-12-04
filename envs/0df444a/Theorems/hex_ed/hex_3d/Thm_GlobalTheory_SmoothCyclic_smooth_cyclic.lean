-- Prove2me | Theorems.hex_ed.hex_3d.Thm_GlobalTheory_SmoothCyclic_smooth_cyclic
-- name    : GlobalTheory.SmoothCyclic.smooth_cyclic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:46.120496+00:00
-- url     : https://prove2.me/theorems/ed3df024-1c28-548d-b9ce-22c4f3369947
-- title:
--   Smooth Cyclic: smooth cyclic
-- statement:
--   The Smooth Cyclic construction uses the smooth cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L555-L574
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L555-L574

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.SmoothCyclic
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {φ : Matrix (Fin n) (Fin n) ℂ → ℝ}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SmoothCyclic.smooth_cyclic (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (τ : D.what₂.Tau) (u : M.sm τ)
    (hu : u ≠ 0) (ℓ : M.H τ →ₗ[ℂ] ℂ) (hℓ : Sobolev₂ (lieAt V τ) (M.rep τ) ℓ)
    (hz : ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ w : M.sm τ, (w : M.H τ) = M.rep τ g u → ℓ w = 0)
    (w : M.sm τ) : ℓ w = 0 := by sorry
