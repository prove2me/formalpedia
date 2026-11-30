-- Prove2me | Theorems.hex_ed.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_dense_compl_coordDiv_5fa47680b7d0
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_dense_compl_coordDiv_5fa47680b7d0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:17:07.990375+00:00
-- url     : https://prove2.me/theorems/edfa756d-f518-5441-8d7f-a1022c36b8da
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit dense compl coord Div 5fa47680b7d0: P2 M Ground Theory Heights  Heights Analytic Limit dense compl coord Div 5fa47680b7d0
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit dense compl coord Div 5fa47680b7d0 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit dense compl coord Div 5fa47680b7d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PRegYoDense.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PRegYoDense.lean#L9-L16

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_e1.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PRegYoDense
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
open ReciprocityTheory.AnForm.A (coordDiv)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_dense_compl_coordDiv_5fa47680b7d0 {D : ℕ} (S : Finset (Fin D)) : Dense (coordDiv S)ᶜ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«dense_compl_coordDiv» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_dense_compl_coordDiv_5fa47680b7d0
