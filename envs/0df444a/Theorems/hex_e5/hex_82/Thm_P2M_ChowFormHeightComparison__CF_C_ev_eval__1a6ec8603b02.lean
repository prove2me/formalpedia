-- Prove2me | Theorems.hex_e5.hex_82.Thm_P2M_ChowFormHeightComparison__CF_C_ev_eval__1a6ec8603b02
-- name    : P2M_ChowFormHeightComparison__CF_C_ev_eval__1a6ec8603b02
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:15:59.63514+00:00
-- url     : https://prove2.me/theorems/e582de9f-934d-5863-9cd0-31ef89102c45
-- title:
--   P2 M Chow Form Height Comparison  CF C ev eval  1a6ec8603b02: P2 M Chow Form Height Comparison  CF C ev eval  1a6ec8603b02
-- statement:
--   The P2 M Chow Form Height Comparison  CF C ev eval  1a6ec8603b02 construction uses the P2 M Chow Form Height Comparison  CF C ev eval  1a6ec8603b02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/EvaluationGenEqZero.lean#L63-L69

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {R : Type} [CommRing R] {m : ℕ}
variable {Z : Scheme.{0}} {B : LB Z} {p : Z ⟶ Sp R} {s : Fin m → B.Sec} {σ : R →+* ℂ}

theorem P2M_ChowFormHeightComparison__CF_C_ev_eval__1a6ec8603b02 {U : Z.Opens} {y : CxPts p σ} (hy : y ∈ ptsIn p σ U) (t : Fin m → Γ(Z, U))
    (r : MvPolynomial (Fin m) R) :
    ev p σ U (eval₂ (algX p U) t r) y = eval₂ σ (fun l => ev p σ U (t l) y) r := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«ev_eval₂» := P2M_ChowFormHeightComparison__CF_C_ev_eval__1a6ec8603b02
