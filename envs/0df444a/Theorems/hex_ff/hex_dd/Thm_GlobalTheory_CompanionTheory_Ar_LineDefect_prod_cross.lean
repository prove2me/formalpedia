-- Prove2me | Theorems.hex_ff.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_LineDefect_prod_cross
-- name    : GlobalTheory.CompanionTheory.Ar.LineDefect.prod_cross
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:07:41.501318+00:00
-- url     : https://prove2.me/theorems/ffdd68c3-eadb-481d-b891-ab7baf836ac4
-- title:
--   Line Defect: prod cross
-- statement:
--   The Line Defect construction uses the prod cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionNormIsomorphicLines.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SectionNormIsomorphicLines.lean#L28-L35

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_72.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineDefect
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.LineDefect.prod_cross {F : Type} [Field F] (x : K → F) (hx : ∀ k, x k ≠ 0) {a b : K → ℤ} {α γ : K → ℕ}
    (hd : ∀ k, (α k : ℤ) - γ k = a k - b k) :
    (∏ k, x k ^ a k) * ∏ k, x k ^ γ k = (∏ k, x k ^ b k) * ∏ k, x k ^ α k := by sorry
