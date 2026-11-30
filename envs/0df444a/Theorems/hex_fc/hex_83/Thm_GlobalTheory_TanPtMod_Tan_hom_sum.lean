-- Prove2me | Theorems.hex_fc.hex_83.Thm_GlobalTheory_TanPtMod_Tan_hom_sum
-- name    : GlobalTheory.TanPtMod.Tan.hom_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:46:22.695029+00:00
-- url     : https://prove2.me/theorems/fc83d5f9-6515-5b6e-8438-ebf40feb3611
-- title:
--   Tan: hom sum
-- statement:
--   The Tan construction uses the hom sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EpsZeroPtEpsScalePt.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EpsZeroPtEpsScalePt.lean#L76-L78

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjTangentVectorAddAtPoint
import Definitions.hex_1f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsZeroPtEpsScalePt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.GrpTangentPt
noncomputable section
open GlobalTheory GlobalTheory.TanPtMod
variable {S : Scheme.{0}} {k : Type} [CommRing k] (x : Sp k ⟶ S)
variable (G : Over S) [GrpObj G] [IsCommMonObj G]
variable {x G}

theorem GlobalTheory.TanPtMod.Tan.hom_sum {I : Type} (s : Finset I) (v : I → Tan x G) : (∑ i ∈ s, v i).hom = ∏ i ∈ s, (v i).hom := by sorry
