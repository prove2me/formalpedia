-- Prove2me | Theorems.hex_e2.hex_33.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_proof_d930c8e4e1f9
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_proof_d930c8e4e1f9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:41:08.334164+00:00
-- url     : https://prove2.me/theorems/e2335e39-3b1f-41c8-9acd-aa3f51c1295f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Bounding Kaehler proof d930c8e4e1f9: P2 M Ground Theory Heights  Heights Analytic Limit Bounding Kaehler proof d930c8e4e1f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Bounding Kaehler proof d930c8e4e1f9 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Bounding Kaehler proof d930c8e4e1f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBoundingKaehler.lean#L30-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBoundingKaehler.lean#L30-L67

import Mathlib
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_ef.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StBoundingKaehler
import Definitions.hex_6b.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBoundingKaehler
import Theorems.hex_d2.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_KaehlerBound_proof_2363d5ba854f
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm (levi levi_zero levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_proof_d930c8e4e1f9 : BoundingKaehler.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«BoundingKaehler».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_proof_d930c8e4e1f9
