-- Prove2me | Theorems.hex_f6.hex_20.Thm_PositivityTheory_HtPt_Gh_htDual_le_lat
-- name    : PositivityTheory.HtPt.Gh.htDual_le_lat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:26:14.602048+00:00
-- url     : https://prove2.me/theorems/f620ffe5-dae6-5c64-ac71-becca5158827
-- title:
--   Gh: ht Dual le lat
-- statement:
--   The Gh construction uses the ht Dual le lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModel.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModel.lean#L22-L48

import Mathlib
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
import Definitions.hex_27.hex_31.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelGeo
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_da.hex_c1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
set_option backward.isDefEq.respectTransparency false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gh
open GlobalTheory.CompanionTheory.Ar.LieTangent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)

theorem PositivityTheory.HtPt.Gh.htDual_le_lat {p : ℕ} (hpS : p ∈ S) (s : CMType H ⊕ CMType H) (q q' : Cpt 𝔐.ξ) (hqq : q'.1 ⤳ q.1)
    (hq : InFibre 𝔐.ξ p q) (hu : ∀ p' ∈ S, InFibre 𝔐.ξ p' q → p' = p) (hq' : ∀ p' ∈ S, ¬ InFibre 𝔐.ξ p' q')
    (hreg : ∀ a, 𝔐.emb s a ∈ regAt 𝔐.ξ q) (e : 𝔐.Li)
    (he : e ∈ 𝔐.M.htDual 𝔐.t.PP.L (p ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) q) : e ∈ 𝔐.M.lat q' := by sorry
