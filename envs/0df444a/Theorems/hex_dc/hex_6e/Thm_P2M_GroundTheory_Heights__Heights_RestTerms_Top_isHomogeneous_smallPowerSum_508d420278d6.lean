-- Prove2me | Theorems.hex_dc.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Top_isHomogeneous_smallPowerSum_508d420278d6
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_Top_isHomogeneous_smallPowerSum_508d420278d6
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:33:00.08881+00:00
-- url     : https://prove2.me/theorems/dc6e0589-dd49-480b-a557-df171d3f573c
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms Top is Homogeneous small Power Sum 508d420278d6: P2 M Ground Theory Heights  Heights Rest Terms Top is Homogeneous small Power Sum 508d420278d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms Top is Homogeneous small Power Sum 508d420278d6 construction uses the P2 M Ground Theory Heights  Heights Rest Terms Top is Homogeneous small Power Sum 508d420278d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PSameFactorFormula.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PSameFactorFormula.lean#L49-L52

import Mathlib
import Definitions.hex_e3.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_BlockValue
import Definitions.hex_c7.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsCoinv
import Definitions.hex_5b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsTop
import Definitions.hex_47.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSameFactorFormula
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
open GroundTheory.Heights₂.Heights.RestTerms
open GroundTheory.Heights₂.Heights.RestTerms.Top
open MvPolynomial Finset
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_RestTerms_Top_isHomogeneous_smallPowerSum_508d420278d6 (f r a : ℕ) (c : SmallBlock) (k : ℕ) (τ : Fin f) :
    (smallPowerSum f r a c k τ).IsHomogeneous k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«Top».«isHomogeneous_smallPowerSum» := P2M_GroundTheory_Heights__Heights_RestTerms_Top_isHomogeneous_smallPowerSum_508d420278d6
