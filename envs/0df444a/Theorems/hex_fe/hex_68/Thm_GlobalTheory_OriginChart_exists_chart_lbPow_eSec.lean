-- Prove2me | Theorems.hex_fe.hex_68.Thm_GlobalTheory_OriginChart_exists_chart_lbPow_eSec
-- name    : GlobalTheory.OriginChart.exists_chart_lbPow_eSec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:35:34.096814+00:00
-- url     : https://prove2.me/theorems/fe683683-d397-5dd8-8f1b-7d0a304df0cc
-- title:
--   Origin Chart: exists chart lb Pow e Sec
-- statement:
--   The Origin Chart construction uses the exists chart lb Pow e Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionIndexCovering.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionIndexCovering.lean#L9-L19

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_da.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionIndexCovering
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.OriginChart

theorem GlobalTheory.OriginChart.exists_chart_lbPow_eSec : ∀ (K'' : Type) [Field K''] (P : Out.PolAV (Sp K'')) (N : ℕ),
    ∃ i₀ : (lbPow P.L N).ι, ⊤ ≤ (eSec P.A) ⁻¹ᵁ (lbPow P.L N).U i₀ := by sorry
