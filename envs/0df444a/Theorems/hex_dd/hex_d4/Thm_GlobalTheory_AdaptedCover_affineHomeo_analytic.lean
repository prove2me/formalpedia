-- Prove2me | Theorems.hex_dd.hex_d4.Thm_GlobalTheory_AdaptedCover_affineHomeo_analytic
-- name    : GlobalTheory.AdaptedCover.affineHomeo_analytic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:24:40.381239+00:00
-- url     : https://prove2.me/theorems/ddd4337b-b6ed-5952-a693-b30fa3063821
-- title:
--   Adapted Cover: affine Homeo analytic
-- statement:
--   The Adapted Cover construction uses the affine Homeo analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPolydiscExistsAt.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPolydiscExistsAt.lean#L25-L29

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.AdaptedCover
noncomputable section

theorem GlobalTheory.AdaptedCover.affineHomeo_analytic {e : ℕ} (c : Fin e → ℂ) (ε : ℝ) (hε : ε ≠ 0) :
    AnalyticOnNhd ℂ (affineHomeo c ε hε) Set.univ := by sorry
