-- Prove2me | Theorems.hex_fb.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Flat_monoLines_line_smooth
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.monoLines_line_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:05:36.890509+00:00
-- url     : https://prove2.me/theorems/fb83cf23-399f-5fc6-8c4d-2e3e115b315b
-- title:
--   Flat: mono Lines line smooth
-- statement:
--   The Flat construction uses the mono Lines line smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MonoLinesLineSmooth.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MonoLinesLineSmooth.lean#L22-L27

import Mathlib
import Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
import Definitions.hex_cc.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MonoLinesLineSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.monoLines_line_smooth (M : RootModel Ψ N) (t : ℝ) (m : Option (Ψ × Fin N) →₀ ℕ) (d : ℕ) (k : Fin d) :
    IsSmoothHerm (monoLines (M.line t) m d k) := by sorry
