-- Prove2me | Theorems.hex_ea.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_finsum_finset_sum_comm_36f606115773
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_finsum_finset_sum_comm_36f606115773
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:48:40.046553+00:00
-- url     : https://prove2.me/theorems/eaf1817b-5f54-5140-9c78-6bcd51a6b13b
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow finsum finset sum comm 36f606115773: P2 M Ground Theory Heights  Heights Objects Chow finsum finset sum comm 36f606115773
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow finsum finset sum comm 36f606115773 construction uses the P2 M Ground Theory Heights  Heights Objects Chow finsum finset sum comm 36f606115773 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PObjectsVertPartEq.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PObjectsVertPartEq.lean#L16-L30

import Mathlib
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_f5.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ac.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PObjectsVertPartEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial NumberField VerticalPartMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk)

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_finsum_finset_sum_comm_36f606115773 {α β : Type*} (T : Finset α) (g : β → α → ℝ)
    (h : ∀ a ∈ T, (Function.support fun b => g b a).Finite) :
    ∑ᶠ b, ∑ a ∈ T, g b a = ∑ a ∈ T, ∑ᶠ b, g b a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«finsum_finset_sum_comm» := P2M_GroundTheory_Heights__Heights_ObjectsChow_finsum_finset_sum_comm_36f606115773
