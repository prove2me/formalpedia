-- Prove2me | Theorems.hex_f9.hex_b0.Thm_GlobalTheory_SmoothCyclic_dRep_translate
-- name    : GlobalTheory.SmoothCyclic.dRep_translate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:23:19.999197+00:00
-- url     : https://prove2.me/theorems/f9b00821-a7d7-5cdd-8298-bb76d01c376e
-- title:
--   Smooth Cyclic: d Rep translate
-- statement:
--   The Smooth Cyclic construction uses the d Rep translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L143-L150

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

theorem GlobalTheory.SmoothCyclic.dRep_translate (hσ : IsURepOn (UJset ε) σ) {w : H} (hw : w ∈ smSub ε σ) {g A X : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) (hA : A * g = 1) (hX : X ∈ lieJ ε) : dRep σ X (σ g w) = σ g (dRep σ (A * X * g) w) := by sorry
