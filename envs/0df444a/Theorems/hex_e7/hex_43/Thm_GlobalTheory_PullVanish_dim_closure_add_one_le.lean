-- Prove2me | Theorems.hex_e7.hex_43.Thm_GlobalTheory_PullVanish_dim_closure_add_one_le
-- name    : GlobalTheory.PullVanish.dim_closure_add_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:57:36.778094+00:00
-- url     : https://prove2.me/theorems/e7438f4f-aeaa-5563-9f39-98d1d937e06a
-- title:
--   Pull Vanish: dim closure add one le
-- statement:
--   The Pull Vanish construction uses the dim closure add one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberZeroSmallImage.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberZeroSmallImage.lean#L30-L34

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqMultiDiff
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionCycleFormulaProjectiveStatement
import Definitions.hex_c5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeNatCastOfAddOneLe
import Definitions.hex_5d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LtNatCastOfAddOneLtSucc
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberZeroSmallImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.FibreProj
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PullVanish

theorem GlobalTheory.PullVanish.dim_closure_add_one_le {T : Type*} [TopologicalSpace T] [QuasiSober T] {x y : T}
    (hyx : y ⤳ x) {U : Set T} (hU : IsOpen U) (hy : y ∈ U) (hx : x ∉ U) :
    topologicalKrullDim (closure ({x} : Set T)) + 1 ≤ topologicalKrullDim (closure ({y} : Set T)) := by sorry
