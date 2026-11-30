-- Prove2me | Theorems.hex_f5.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_sum_minor_single
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.sum_minor_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:58.053298+00:00
-- url     : https://prove2.me/theorems/f5ae123a-b727-4d98-b130-32053ae8b31e
-- title:
--   Frame At: sum minor single
-- statement:
--   The Frame At construction uses the sum minor single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L236-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L236-L250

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

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.sum_minor_single {R : Type} [CommRing R] {N : ℕ} (c : Finset (Fin N) → R) (M : Matrix (Fin N) (Fin N) R)
    (a₀ : Fin N) : ∑ I, c I * minorIJ M I {a₀} = ∑ a, c {a} * M a a₀ := by sorry
