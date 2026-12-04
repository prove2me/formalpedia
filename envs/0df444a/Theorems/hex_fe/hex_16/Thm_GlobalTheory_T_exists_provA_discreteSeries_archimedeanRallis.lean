-- Prove2me | Theorems.hex_fe.hex_16.Thm_GlobalTheory_T_exists_provA_discreteSeries_archimedeanRallis
-- name    : GlobalTheory.T.exists_provA_discreteSeries_archimedeanRallis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:40:38.728652+00:00
-- url     : https://prove2.me/theorems/fe167212-0792-548d-8f2e-065a0e08471d
-- title:
--   T: exists prov A discrete Series archimedean Rallis
-- statement:
--   The T construction uses the exists prov A discrete Series archimedean Rallis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealPlaceThetaObjectsTheoremARPartsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRealPlaceThetaObjectsTheoremARPartsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_36.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealPlaceThetaObjectsTheoremARParts
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_8f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealPlaceThetaObjectsTheoremARPartsStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_provA_discreteSeries_archimedeanRallis : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∃ X : ProvA, (∀ (p q : ℕ) (lam : Ix p q → ℚ), IsParam lam → HasParam (X.ds p q lam) lam) ∧ DiscreteSeriesBlattner X ∧ admQ5 X ∧ ArchimedeanRallisFirst X ∧ ArchimedeanRallisSecond X ∧ ArchimedeanRallisUpDownLine X ∧ ArchimedeanRallisFifth X := by sorry
