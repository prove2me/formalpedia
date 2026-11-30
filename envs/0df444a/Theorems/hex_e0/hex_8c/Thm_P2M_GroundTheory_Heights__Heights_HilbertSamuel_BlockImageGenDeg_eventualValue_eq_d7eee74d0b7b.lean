-- Prove2me | Theorems.hex_e0.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eventualValue_eq_d7eee74d0b7b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eventualValue_eq_d7eee74d0b7b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:07.401691+00:00
-- url     : https://prove2.me/theorems/e08ce888-6081-4eb0-9d96-172438e099be
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg eventual Value eq d7eee74d0b7b: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg eventual Value eq d7eee74d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg eventual Value eq d7eee74d0b7b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Gen Deg eventual Value eq d7eee74d0b7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L84-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageGenDeg.lean#L84-L93

import Mathlib
import Definitions.hex_7c.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageGenDeg
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_3c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Statements
import Definitions.hex_ed.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenFibreHomog
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_2e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHeightsirationalHilb
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_a0.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageGenDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageGenDeg
open GroundTheory.Heights₂.Heights.NumbersDVR (hilbFn mixedDiff diffStep eventualValue intNum)
open fwdDiff

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eventualValue_eq_d7eee74d0b7b {K : Type*} (f : (K → ℤ) → ℤ) (e : ℚ) (h : ∀ᶠ m in Filter.atTop, (f m : ℚ) = e) :
    (eventualValue f : ℚ) = e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageGenDeg».«eventualValue_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageGenDeg_eventualValue_eq_d7eee74d0b7b
