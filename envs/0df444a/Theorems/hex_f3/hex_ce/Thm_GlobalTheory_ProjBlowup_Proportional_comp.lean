-- Prove2me | Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
-- name    : GlobalTheory.ProjBlowup.Proportional.comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:49:33.695159+00:00
-- url     : https://prove2.me/theorems/f3ce04e8-23ea-49d6-8ee7-50a91904c478
-- title:
--   Proportional: comp
-- statement:
--   The Proportional construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/Proportional.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/Proportional.lean#L22-L27

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Proportional
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.ProjBlowup
variable {R : Type} [CommRing R] {X W T : Scheme.{0}} {L : LB X} {m : ℕ}

theorem GlobalTheory.ProjBlowup.Proportional.comp {σ : Fin (m + 1) → L.Sec} {g : W ⟶ X} {ψ : W ⟶ PSpace R m} (h : Proportional σ g ψ)
    (d : T ⟶ W) : Proportional σ (d ≫ g) (d ≫ ψ) := by sorry
