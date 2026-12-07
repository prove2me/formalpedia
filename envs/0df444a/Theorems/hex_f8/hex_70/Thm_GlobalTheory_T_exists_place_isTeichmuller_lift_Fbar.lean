-- Prove2me | Theorems.hex_f8.hex_70.Thm_GlobalTheory_T_exists_place_isTeichmuller_lift_Fbar
-- name    : GlobalTheory.T.exists_place_isTeichmuller_lift_Fbar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:31:16.139263+00:00
-- url     : https://prove2.me/theorems/f8706347-e338-5955-8911-28245a79f76b
-- title:
--   T: exists place is Teichmuller lift Fbar
-- statement:
--   The T construction uses the exists place is Teichmuller lift Fbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPlaceIsTeichmullerLiftFbarStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPlaceIsTeichmullerLiftFbarStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPlaceIsTeichmullerLiftFbar
import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_3e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPlaceIsTeichmullerLiftFbarStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_place_isTeichmuller_lift_Fbar : ∀ (g : ℕ) [Fact g.Prime] (t : Formalism.CyclotomicNorms.Fbar g →* ℂ), (∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y) → ∃ (A : ValuationSubring ℂ) (κ : IsLocalRing.ResidueField A ≃+* Formalism.CyclotomicNorms.Fbar g), IsTeich A κ t := by sorry
