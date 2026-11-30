-- Prove2me | Theorems.hex_f5.hex_1b.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Red_cG_pull1_1b4301f8b9df
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Red_cG_pull1_1b4301f8b9df
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:29:26.468876+00:00
-- url     : https://prove2.me/theorems/f51b486a-c871-52e6-9650-3ba9a238ac23
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Red c G pull1 1b4301f8b9df: P2 M Fubini Study Chow Height Formula  Adr Red c G pull1 1b4301f8b9df
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Red c G pull1 1b4301f8b9df construction uses the P2 M Fubini Study Chow Height Formula  Adr Red c G pull1 1b4301f8b9df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsDPMorphismId.lean#L226-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsDPMorphismId.lean#L226-L233

import Mathlib
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
import Definitions.hex_27.hex_48.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsFilEqBot
import Definitions.hex_81.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsDPMorphismId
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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X X₀ : Scheme.{0}}
variable {κ : DividedPowers I} {R₀ : Type} [CommRing R₀] {π : R →+* R₀} {s : X ⟶ Sp R} {s₀ : X₀ ⟶ Sp R₀}
  {i : X₀ ⟶ X} (h : Red κ π s s₀ i)
variable {K : Type} (U : K → X.Opens)

theorem P2M_FubiniStudyChowHeightFormula__Adr_Red_cG_pull1_1b4301f8b9df : Function.Bijective (h.cG U).pull1 := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Red».«cG_pull1» := P2M_FubiniStudyChowHeightFormula__Adr_Red_cG_pull1_1b4301f8b9df
