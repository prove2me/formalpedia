-- Prove2me | Theorems.hex_f0.hex_a4.Thm_GlobalTheory_SmoothCyclic_dRep_lin_fam
-- name    : GlobalTheory.SmoothCyclic.dRep_lin_fam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:23:14.849218+00:00
-- url     : https://prove2.me/theorems/f0a42d26-170b-538d-ab61-c0f8f857bdbf
-- title:
--   Smooth Cyclic: d Rep lin fam
-- statement:
--   The Smooth Cyclic construction uses the d Rep lin fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L232-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWordTranslate.lean#L232-L254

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

theorem GlobalTheory.SmoothCyclic.dRep_lin_fam {h : H} (hh : h ∈ famSub ε σ) {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieJ ε)
    (hY : Y ∈ lieJ ε) (a b : ℝ) : dRep σ (a • X + b • Y) h = a • dRep σ X h + b • dRep σ Y h := by sorry
