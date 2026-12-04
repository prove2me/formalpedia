-- Prove2me | Theorems.hex_f0.hex_57.Thm_GlobalTheory_Adelic_HermSys_IsAlgebraicData_finSize_coords_pos
-- name    : GlobalTheory.Adelic.HermSys.IsAlgebraicData.finSize_coords_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:18.622491+00:00
-- url     : https://prove2.me/theorems/f057b4ca-5810-5235-9eb5-4dc5e1e9c9cb
-- title:
--   Is Algebraic Data: fin Size coords pos
-- statement:
--   The Is Algebraic Data construction uses the fin Size coords pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHeightIffOfDegreeEq.lean#L261-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHeightIffOfDegreeEq.lean#L261-L262

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
open GlobalTheory.Adelic.HermSys
variable {F : Type} [Field F] [NumberField F] (T : HermSys F)
variable {K : Type} [Field K] {φ : F →+* K} {σ : F →+* ℂ}
variable {T}

theorem GlobalTheory.Adelic.HermSys.IsAlgebraicData.finSize_coords_pos (h : T.IsAlgebraicData) (v : AbsoluteValue K ℝ) (x : T.PtOver φ) :
    0 < finSize T.w φ v (T.coords x.1) := by sorry
