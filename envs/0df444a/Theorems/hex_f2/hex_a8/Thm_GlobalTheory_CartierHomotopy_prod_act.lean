-- Prove2me | Theorems.hex_f2.hex_a8.Thm_GlobalTheory_CartierHomotopy_prod_act
-- name    : GlobalTheory.CartierHomotopy.prod_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:27:43.407851+00:00
-- url     : https://prove2.me/theorems/f2a88027-ee55-5c8c-8719-83548c610552
-- title:
--   Cartier Homotopy: prod act
-- statement:
--   The Cartier Homotopy construction uses the prod act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CartierProjectionProperties.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/CartierProjectionProperties.lean#L36-L44

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_49.hex_ab.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EulerContractionCartanFormula
import Definitions.hex_ed.hex_c4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionPthPower
import Definitions.hex_b1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTopStatement
import Definitions.hex_97.hex_4f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionProperties
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.CartierHomotopy
variable {K : Type} [Field K]

theorem GlobalTheory.CartierHomotopy.prod_act {n : ℕ} (A : Fin n → AddMonoid.End (abelian₂ K)) (B : Fin n → AddMonoid.End K) (w : abelian₂ K)
    (hAB : ∀ i c, A i (c • w) = B i c • w) (L : List (Fin n)) (c : K) :
    (L.map A).prod (c • w) = (L.map B).prod c • w := by sorry
