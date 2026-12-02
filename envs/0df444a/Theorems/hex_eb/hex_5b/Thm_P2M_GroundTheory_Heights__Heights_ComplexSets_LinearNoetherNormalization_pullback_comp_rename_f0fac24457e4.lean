-- Prove2me | Theorems.hex_eb.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_pullback_comp_rename_f0fac24457e4
-- name    : P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_pullback_comp_rename_f0fac24457e4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:43:00.648287+00:00
-- url     : https://prove2.me/theorems/eb5bd992-953a-56d8-81a4-ed93516465ed
-- title:
--   P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization pullback comp rename f0fac24457e4: P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization pullback
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization pullback comp rename f0fac24457e4 construction uses the P2 M Ground Theory Heights  Heights Complex Sets Linear Noether Normalization pullback comp rename f0fac24457e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLinearNoetherNormalization.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PLinearNoetherNormalization.lean#L37-L42

import Mathlib
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_pullback_comp_rename_f0fac24457e4 {d e n : ℕ} (h : e ≤ d)
    (A : Matrix (Fin d) (Fin n) ℂ) :
    (pullback A).comp (rename (Fin.castLE h)) = pullback (A.submatrix (Fin.castLE h) id) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexSets».«LinearNoetherNormalization».«pullback_comp_rename» := P2M_GroundTheory_Heights__Heights_ComplexSets_LinearNoetherNormalization_pullback_comp_rename_f0fac24457e4
