-- Prove2me | Theorems.hex_e8.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_lemmaEEnergy_step_e10b89ec391b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_lemmaEEnergy_step_e10b89ec391b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:10.209696+00:00
-- url     : https://prove2.me/theorems/e81f7c7b-e58b-57f5-9604-ed27feca725d
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit lemma EEnergy step e10b89ec391b: P2 M Ground Theory Heights  Heights Analytic Limit lemma EEnergy step e10b89ec391b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit lemma EEnergy step e10b89ec391b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit lemma EEnergy step e10b89ec391b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaEEnergy.lean#L10-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaEEnergy.lean#L10-L44

import Mathlib
import Definitions.hex_09.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEEnergy
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_41.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEEnergy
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
open ReciprocityTheory.AnForm.M

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_lemmaEEnergy_step_e10b89ec391b {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (n + 1) X) (Om : KaehlerForm A) (u : Fin (n + 1) → X → ℝ) (w : X → ℝ)
    (hu : ∀ i, A.Smooth (u i)) (hpsh : ∀ i, IsPsh A (potForm Om.pot (u i))) (j : Fin (n + 1))
    (hj : ∀ x, -1 ≤ u j x ∧ u j x ≤ 0) (hw : A.Smooth w) (hwp : IsPsh A (potForm Om.pot w)) :
    mInt A (fun i => potForm Om.pot (u i)) (fun x => -w x) ≤
      mInt A (fun i => potForm Om.pot (Function.update u j 0 i)) (fun x => -w x) + Om.vol := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«lemmaEEnergy_step» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_lemmaEEnergy_step_e10b89ec391b
