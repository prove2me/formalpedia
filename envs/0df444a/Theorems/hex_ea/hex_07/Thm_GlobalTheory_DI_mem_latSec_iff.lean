-- Prove2me | Theorems.hex_ea.hex_07.Thm_GlobalTheory_DI_mem_latSec_iff
-- name    : GlobalTheory.DI.mem_latSec_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:19:06.193482+00:00
-- url     : https://prove2.me/theorems/ea071bb7-96a7-59d9-bd4f-f43949b5d5d3
-- title:
--   DI: mem lat Sec iff
-- statement:
--   The DI construction uses the mem lat Sec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CechLogFormsFrobeniusLift.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CechLogFormsFrobeniusLift.lean#L22-L24

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_28.hex_d3.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_SplittingLocalIntegralityStatement
import Definitions.hex_fc.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtDAlgebraMapPowCharMul
import Definitions.hex_fa.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsGamma
import Definitions.hex_76.hex_87.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_FrobLiftPsiNatCastMul
import Definitions.hex_a9.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHOfIsFrob
import Definitions.hex_28.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedFrobLogForm
import Definitions.hex_f7.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFormsEqBotOfLtCard
import Definitions.hex_b3.hex_38.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExteriorDerivativeIsDifferential
import Definitions.hex_36.hex_b7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogFormsGeneratedDlog
import Definitions.hex_dd.hex_e1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_RegularFunctionsPthPowerTwist
import Definitions.hex_f1.hex_4c.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CechLogFormsFrobeniusLift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.LogPair GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DI

theorem GlobalTheory.DI.mem_latSec_iff {X : Scheme.{0}} {V : Type} [AddCommGroup V] (M : X → AddSubgroup V) (U : X.Opens)
    (v : V) : v ∈ latSec M U ↔ ∀ y ∈ U, v ∈ M y := by sorry
