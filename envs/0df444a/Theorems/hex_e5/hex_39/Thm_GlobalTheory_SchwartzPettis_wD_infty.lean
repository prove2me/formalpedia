-- Prove2me | Theorems.hex_e5.hex_39.Thm_GlobalTheory_SchwartzPettis_wD_infty
-- name    : GlobalTheory.SchwartzPettis.wD_infty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:59:37.576504+00:00
-- url     : https://prove2.me/theorems/e539f573-ed68-4f37-9de3-3fb823e99c91
-- title:
--   Schwartz Pettis: w D infty
-- statement:
--   The Schwartz Pettis construction uses the w D infty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegral.lean#L77-L77

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchwartzPettis.wD_infty (k n : ℕ) (f : 𝓢(V, ℂ)) : wD k n f OnePoint.infty = 0 := by sorry
