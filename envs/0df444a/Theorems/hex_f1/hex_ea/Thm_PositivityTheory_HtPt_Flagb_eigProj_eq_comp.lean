-- Prove2me | Theorems.hex_f1.hex_ea.Thm_PositivityTheory_HtPt_Flagb_eigProj_eq_comp
-- name    : PositivityTheory.HtPt.Flagb.eigProj_eq_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:32:57.638136+00:00
-- url     : https://prove2.me/theorems/f1ea3ebf-eece-5489-aea8-52b7eca4c99e
-- title:
--   Flagb: eig Proj eq comp
-- statement:
--   The Flagb construction uses the eig Proj eq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ChartMonNeZero.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ChartMonNeZero.lean#L40-L44

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
import Definitions.hex_f7.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbGeo
import Definitions.hex_4e.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChartMonNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
variable {𝔐}

theorem PositivityTheory.HtPt.Flagb.eigProj_eq_comp (ρΩ : 𝓞 E →+* Module.End Ω (Module.Dual Ω 𝔐.Li))
    (h : ∀ (a : 𝓞 E) (w : Module.Dual Ω 𝔐.Li), ρΩ a w = w ∘ₗ 𝔐.ρ (H.bar a)) (σ' : E →+* Ω)
    (w : Module.Dual Ω 𝔐.Li) : eigProj ρΩ σ' w = w ∘ₗ prj 𝔐 σ' := by sorry
