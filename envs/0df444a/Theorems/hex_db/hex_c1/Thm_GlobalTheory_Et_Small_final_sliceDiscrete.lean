-- Prove2me | Theorems.hex_db.hex_c1.Thm_GlobalTheory_Et_Small_final_sliceDiscrete
-- name    : GlobalTheory.Et.Small.final_sliceDiscrete
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:44.752304+00:00
-- url     : https://prove2.me/theorems/dbc191cf-3657-5048-8baf-4ac17ff62d37
-- title:
--   Small: final slice Discrete
-- statement:
--   The Small construction uses the final slice Discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L132-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L132-L153

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Small
universe w w' v₁ v₂ v₃ u₁ u₂ u₃

theorem GlobalTheory.Et.Small.final_sliceDiscrete {C : Type u₁} [Category.{v₁} C] (X : C) (U : Cᵒᵖ) : (sliceDiscrete X U).Final := by sorry
