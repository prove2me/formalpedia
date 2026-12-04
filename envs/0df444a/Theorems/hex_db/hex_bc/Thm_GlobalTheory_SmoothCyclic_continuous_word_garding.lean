-- Prove2me | Theorems.hex_db.hex_bc.Thm_GlobalTheory_SmoothCyclic_continuous_word_garding
-- name    : GlobalTheory.SmoothCyclic.continuous_word_garding
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:23:07.508278+00:00
-- url     : https://prove2.me/theorems/dbbc881d-e8a6-5b25-8d06-25b580f81596
-- title:
--   Smooth Cyclic: continuous word garding
-- statement:
--   The Smooth Cyclic construction uses the continuous word garding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L398-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L398-L414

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

theorem GlobalTheory.SmoothCyclic.continuous_word_garding [CompleteSpace H] [Nontrivial H] (hσ : IsURepOn (UJset ε) σ)
    (hirr : IsIrredOn (UJset ε) σ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {l : List (Matrix (Fin n) (Fin n) ℂ)} (hl : ∀ X ∈ l, X ∈ lieJ ε) :
    Continuous fun w => l.foldr (dRep σ) (garding hσ hφ.continuous hφc w) := by sorry
