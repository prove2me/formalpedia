-- Prove2me | Theorems.hex_df.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_ColFac_line
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.ColFac.line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:34:53.163816+00:00
-- url     : https://prove2.me/theorems/dfe36dff-dbea-4805-bc43-46a48c5500fb
-- title:
--   Col Fac: line
-- statement:
--   The Col Fac construction uses the line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L531-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L531-L551

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.ColFac.line {Ω : Type} [Field Ω] {R : Subring Ω} {a r : ℕ} (hr : r = 1) (M : Matrix (Fin a) (Fin r) Ω)
    (T : Matrix (Fin r) (Fin r) Ω) (i₀ : Fin r) (j₀ : Fin a) (hz : M j₀ i₀ ≠ 0) (hrat : ∀ j, M j i₀ / M j₀ i₀ ∈ R)
    {X v : Ω} (hv : v ≠ 0) (hvR : v ∈ R) (hvi : v⁻¹ ∈ R) (h : T i₀ i₀ * M j₀ i₀ = X * v) :
    ColFac R (M * T) X := by sorry
