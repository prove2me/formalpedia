-- Prove2me | Theorems.hex_ff.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_CP_chernCoeff_posDef_5a87201b269f
-- name    : P2M_GroundTheory_Heights__Heights_CP_chernCoeff_posDef_5a87201b269f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:02.909751+00:00
-- url     : https://prove2.me/theorems/ffe7d7b5-2a59-4489-a076-f3fd2d8d4fe3
-- title:
--   P2 M Ground Theory Heights  Heights CP chern Coeff pos Def 5a87201b269f: P2 M Ground Theory Heights  Heights CP chern Coeff pos Def 5a87201b269f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chern Coeff pos Def 5a87201b269f construction uses the P2 M Ground Theory Heights  Heights CP chern Coeff pos Def 5a87201b269f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L171-L186

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_chernCoeff_posDef_5a87201b269f (i : Fin (N + 1)) (z : Fin N → ℂ) : (chernCoeff i z).PosDef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chernCoeff_posDef» := P2M_GroundTheory_Heights__Heights_CP_chernCoeff_posDef_5a87201b269f
