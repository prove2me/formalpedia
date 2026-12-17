-- Prove2me | Theorems.hex_ea.hex_e9.Thm_GlobalTheory_FieldPair_AdjUp_map_maximalIdeal_equiv
-- name    : GlobalTheory.FieldPair.AdjUp.map_maximalIdeal_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:28:52.573486+00:00
-- url     : https://prove2.me/theorems/eae93b9b-ebda-54d9-b722-ac391621af19
-- title:
--   Adj Up: map maximal Ideal equiv
-- statement:
--   The Adj Up construction uses the map maximal Ideal equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogResidueDominantCartier.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogResidueDominantCartier.lean#L53-L66

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkEquivOfFromSpecStalk
import Definitions.hex_fe.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltAlongPlaceNeighboursRingEquiv
import Definitions.hex_b1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrepancyFormulaDivisor
import Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalTopFormPullbackBijectiveBirational
import Definitions.hex_76.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtFnOfOfNotMem
import Definitions.hex_95.hex_9a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CanonicalDivisorBirationalCompare
import Definitions.hex_4e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogResidueDominantCartier
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.AdjUp

theorem GlobalTheory.FieldPair.AdjUp.map_maximalIdeal_equiv {R R' : Type*} [CommRing R] [CommRing R'] [IsLocalRing R]
    [IsLocalRing R'] (φ : R ≃+* R') :
    (IsLocalRing.maximalIdeal R).map φ = IsLocalRing.maximalIdeal R' := by sorry
