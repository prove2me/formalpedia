-- Prove2me | Theorems.hex_e4.hex_e5.Thm_GlobalTheory_T_geometricallyIrreducible_components_weberValues
-- name    : GlobalTheory.T.geometricallyIrreducible_components_weberValues
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T20:45:22.440582+00:00
-- url     : https://prove2.me/theorems/e4e5b7ad-05da-5a54-9cdd-79946e7b2bb7
-- title:
--   T: geometrically Irreducible components weber Values
-- statement:
--   The T construction uses the geometrically Irreducible components weber Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/GeometricallyIrreducibleComponentsWeberValuesStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/GeometricallyIrreducibleComponentsWeberValuesStatement.lean#L10-L11

import Mathlib
import Definitions.hex_01.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIrreducibleComponentsWeberValues
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_18.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyIrreducibleComponentsWeberValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.geometricallyIrreducible_components_weberValues : ∀ (D : D7) (Q : Par D), Q.Pins → ∀ j, Formalism.L2.Pj.InR D j → ∀ (l' : Level Q.H) (Xo' : Moduli (Q.Dw j) l') (c' : Coeff l') (n : ℕ), 0 < n → l'.M' ∣ n → (WeberIn Q.H c'.F n ∨ CurveOver Q.H c'.F n) → FnAlgClosed Xo' c' := by sorry
