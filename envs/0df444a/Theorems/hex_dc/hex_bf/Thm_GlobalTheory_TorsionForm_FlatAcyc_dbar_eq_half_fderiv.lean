-- Prove2me | Theorems.hex_dc.hex_bf.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_eq_half_fderiv
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dbar_eq_half_fderiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:40:40.383099+00:00
-- url     : https://prove2.me/theorems/dcbf9d44-d2e1-4683-bbba-d24d1baa7aee
-- title:
--   Flat Acyc: dbar eq half fderiv
-- statement:
--   The Flat Acyc construction uses the dbar eq half fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WedgeContrSelfApply.lean#L15-L16

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {g : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [Module ℂ W]
  [SMulCommClass ℝ ℂ W] [ContinuousConstSMul ℂ W]

theorem GlobalTheory.TorsionForm.FlatAcyc.dbar_eq_half_fderiv (F : (Fin g → ℂ) → W) (z v : Fin g → ℂ) :
    d01 F z v = (1 / 2 : ℂ) • (fderiv ℝ F z v + Complex.I • fderiv ℝ F z (Complex.I • v)) := by sorry
