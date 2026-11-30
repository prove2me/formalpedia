-- Prove2me | Theorems.hex_f1.hex_bb.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_hor_cd
-- name    : GlobalTheory.TorsionForm.SuperconnSmooth.hor_cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:18:51.920163+00:00
-- url     : https://prove2.me/theorems/f1bbf765-be3c-5d9c-ac4d-9d758fd2f256
-- title:
--   Superconn Smooth: hor cd
-- statement:
--   The Superconn Smooth construction uses the hor cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean#L97-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionContDiffOn.lean#L97-L105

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

theorem GlobalTheory.TorsionForm.SuperconnSmooth.hor_cd (hτ : IsPeriodMap B τ) (v : E) :
    ContDiffOn ℝ ∞ (fun P : Pt E g => hor τ P v) (cov B g) := by sorry
