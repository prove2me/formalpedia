-- Prove2me | Theorems.hex_fd.hex_e9.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_hor_eq
-- name    : GlobalTheory.TorsionForm.SuperconnSmooth.hor_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:49.739003+00:00
-- url     : https://prove2.me/theorems/fde9c250-c2c4-59eb-8ca9-7253e225d9c2
-- title:
--   Superconn Smooth: hor eq
-- statement:
--   The Superconn Smooth construction uses the hor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean#L70-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean#L70-L86

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.TorsionForm.SuperconnSmooth.hor_eq (hτ : IsPeriodMap B τ) {P : Pt E g} (hP : P ∈ cov B g) (v : E) :
    hor τ P v = (v, fun i => ∑ j, (flat τ P (Sum.inl j) : ℂ) * fderiv ℂ (fun b => τ b j i) P.1 v) := by sorry
