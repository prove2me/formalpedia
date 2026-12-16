-- Prove2me | Theorems.hex_e3.hex_a7.Thm_GlobalTheory_Poinc_leadingTermLemmas_prod_pow_mem
-- name    : GlobalTheory.Poinc.leadingTermLemmas.prod_pow_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:33:16.491797+00:00
-- url     : https://prove2.me/theorems/e3a7074e-87db-5faf-a323-c6eb5c3dee64
-- title:
--   leading Term Lemmas: prod pow mem
-- statement:
--   The leading Term Lemmas construction uses the prod pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproximateSeriesLeadingTermFourierSystem.lean#L85-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproximateSeriesLeadingTermFourierSystem.lean#L85-L88

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruentTupleUnimodularImageOrLarge
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproximateSeriesLeadingTermFourierSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.leadingTermLemmas

theorem GlobalTheory.Poinc.leadingTermLemmas.prod_pow_mem {V ι : Type} [CommRing V] (I : Ideal V) (t : ι → V) (ht : ∀ i, t i ∈ I) (n : ι → ℕ) (S : Finset ι) :
    ∏ i ∈ S, t i ^ n i ∈ I ^ (∑ i ∈ S, n i) := by sorry
