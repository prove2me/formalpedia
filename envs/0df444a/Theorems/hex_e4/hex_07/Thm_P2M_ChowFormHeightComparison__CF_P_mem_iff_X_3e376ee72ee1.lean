-- Prove2me | Theorems.hex_e4.hex_07.Thm_P2M_ChowFormHeightComparison__CF_P_mem_iff_X_3e376ee72ee1
-- name    : P2M_ChowFormHeightComparison__CF_P_mem_iff_X_3e376ee72ee1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:14:41.575561+00:00
-- url     : https://prove2.me/theorems/e407f2d3-8ffc-5b96-add7-5ec45fbf9884
-- title:
--   P2 M Chow Form Height Comparison  CF P mem iff X 3e376ee72ee1: P2 M Chow Form Height Comparison  CF P mem iff X 3e376ee72ee1
-- statement:
--   The P2 M Chow Form Height Comparison  CF P mem iff X 3e376ee72ee1 construction uses the P2 M Chow Form Height Comparison  CF P mem iff X 3e376ee72ee1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L205-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L205-L214

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}

theorem P2M_ChowFormHeightComparison__CF_P_mem_iff_X_3e376ee72ee1 (hE : Emb p s) (j : Fin m) (z : Z) : z ∈ nonzeroLocus (s j) ↔ X j ∉ ptIdeal p s z := by sorry

alias «ChowFormHeightComparison₂».«CF».«P».«mem_iff_X» := P2M_ChowFormHeightComparison__CF_P_mem_iff_X_3e376ee72ee1
