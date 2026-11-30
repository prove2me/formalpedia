-- Prove2me | Theorems.hex_fe.hex_20.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_hasDiv
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.hasDiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:25:51.048424+00:00
-- url     : https://prove2.me/theorems/fe200e11-5734-570e-ba3f-d15ae1d5500f
-- title:
--   Unit Product Combination: has Div
-- statement:
--   The Unit Product Combination construction uses the has Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ValFUnitNeZero.lean#L84-L89

import Mathlib
import Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
import Definitions.hex_c2.hex_85.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ValFUnitNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ZH GlobalTheory.ZH.RatModel
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.UnitProductCombination
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {H : LB M.Z}

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.hasDiv (hH : H.IsLB) {e : H.ι → Ω} (he : M.GenTriv H e) {J : Type}
    {s : J → H.Sec} {t : J → Ω} (hv : ∀ k, M.HasVal e (s k) (t k)) (hs : ⨆ k, nonzeroLocus (s k) = ⊤) :
    M.HasDiv t := by sorry
