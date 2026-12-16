-- Prove2me | Theorems.hex_de.hex_d5.Thm_GlobalTheory_UpperGrowth_upd_diff
-- name    : GlobalTheory.UpperGrowth.upd_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:26:03.26424+00:00
-- url     : https://prove2.me/theorems/ded5239f-f1f0-519a-91d3-ed804cf70df2
-- title:
--   Upper Growth: upd diff
-- statement:
--   The Upper Growth construction uses the upd diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialGrowthUpperHalfLog.lean#L203-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialGrowthUpperHalfLog.lean#L203-L208

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UpperGrowth
open Complex

theorem GlobalTheory.UpperGrowth.upd_diff {n a : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (logDom n a))
    {p : Fin n → ℂ} (hp : p ∈ logDom n a) (i : Fin n) {D : Set ℂ}
    (hD : ∀ z ∈ D, if (i : ℕ) < a then z.re < 0 else ‖z‖ < 1) :
    DifferentiableOn ℂ (fun z => F (Function.update p i z)) D := by sorry
