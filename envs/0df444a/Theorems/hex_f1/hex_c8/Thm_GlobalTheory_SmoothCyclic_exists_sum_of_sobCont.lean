-- Prove2me | Theorems.hex_f1.hex_c8.Thm_GlobalTheory_SmoothCyclic_exists_sum_of_sobCont
-- name    : GlobalTheory.SmoothCyclic.exists_sum_of_sobCont
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:23:25.452831+00:00
-- url     : https://prove2.me/theorems/f1c858ea-7317-5f4f-b709-8ec8f9ea7486
-- title:
--   Smooth Cyclic: exists sum of sob Cont
-- statement:
--   The Smooth Cyclic construction uses the exists sum of sob Cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L350-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L350-L376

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

theorem GlobalTheory.SmoothCyclic.exists_sum_of_sobCont (hσ : IsURepOn (UJset ε) σ) {ℓ : H →ₗ[ℂ] ℂ} (hℓ : Sobolev₂ (lieJ ε : Set _) σ ℓ) :
    ∃ (m : ℕ) (l : Fin m → List (Matrix (Fin n) (Fin n) ℂ)) (f : Fin m → (H →L[ℂ] ℂ)),
      (∀ i, ∀ X ∈ l i, X ∈ lieJ ε) ∧ ∀ w ∈ smSub ε σ, ℓ w = ∑ i, f i ((l i).foldr (dRep σ) w) := by sorry
