-- Prove2me | Theorems.hex_f7.hex_c6.Thm_GlobalTheory_Et_Small_good_small
-- name    : GlobalTheory.Et.Small.good_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:45.399858+00:00
-- url     : https://prove2.me/theorems/f7c6bf24-d543-5e95-9561-195f94ceed0a
-- title:
--   Small: good small
-- statement:
--   The Small construction uses the good small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L163-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NonemptyEquivEllAdicCohomology.lean#L163-L175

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
set_option backward.isDefEq.respectTransparency.types false

theorem GlobalTheory.Et.Small.good_small (X : Scheme.{0}) :
    Good ((Scheme.ProEt.forget X).sheafPushforwardContinuous Ab.{1} (Scheme.ProEt.topology X)
      (Scheme.proetaleTopology.over X)) := by sorry
