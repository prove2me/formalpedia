-- Prove2me | Theorems.hex_f2.hex_03.Thm_GlobalTheory_ModuliProbe_zeta_prim
-- name    : GlobalTheory.ModuliProbe.zeta_prim
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:08:22.589659+00:00
-- url     : https://prove2.me/theorems/f203cd9a-472d-4288-8b05-02a087b0b8e2
-- title:
--   Moduli Probe: zeta prim
-- statement:
--   The Moduli Probe construction uses the zeta prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/ModuliNonemptyOfObj.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/ModuliNonemptyOfObj.lean#L24-L25

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ModuliProbe
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ModuliProbe.zeta_prim (n : ℕ) (hn : 0 < n) : IsPrimitiveRoot (zeta n) n := by sorry
