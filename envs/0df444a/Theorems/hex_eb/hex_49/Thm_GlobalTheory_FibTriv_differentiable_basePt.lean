-- Prove2me | Theorems.hex_eb.hex_49.Thm_GlobalTheory_FibTriv_differentiable_basePt
-- name    : GlobalTheory.FibTriv.differentiable_basePt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:20:47.127165+00:00
-- url     : https://prove2.me/theorems/eb49ec47-fd33-52ca-9fbe-c1705b2626bb
-- title:
--   Fib Triv: differentiable base Pt
-- statement:
--   The Fib Triv construction uses the differentiable base Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L33-L34

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableProdPt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.LineForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.FibTriv

theorem GlobalTheory.FibTriv.differentiable_basePt {d : ℕ} : Differentiable ℂ (basePt (d := d)) := by sorry
