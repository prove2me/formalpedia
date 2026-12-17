-- Prove2me | Theorems.hex_ed.hex_66.Thm_GlobalTheory_FibTriv_differentiable_prodPt
-- name    : GlobalTheory.FibTriv.differentiable_prodPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:09:44.155617+00:00
-- url     : https://prove2.me/theorems/ed666ce9-9531-5bc2-b79b-34c29b62721d
-- title:
--   Fib Triv: differentiable prod Pt
-- statement:
--   The Fib Triv construction uses the differentiable prod Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L36-L40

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

theorem GlobalTheory.FibTriv.differentiable_prodPt {d : ℕ} : Differentiable ℂ fun z : V d × ℂ => prodPt z.1 z.2 := by sorry
