-- Prove2me | Theorems.hex_f8.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_PB_FrameTrans_colFrame_injective
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FrameTrans.colFrame_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:11:44.990127+00:00
-- url     : https://prove2.me/theorems/f8aac732-0e67-4446-ab23-7b5b714055f5
-- title:
--   Frame Trans: col Frame injective
-- statement:
--   The Frame Trans construction uses the col Frame injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsTriangularRegularFrameChange.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsTriangularRegularFrameChange.lean#L11-L18

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_83.hex_69.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTriangularRegularFrameChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FrameTrans

theorem GlobalTheory.CompanionTheory.Ar.PB.FrameTrans.colFrame_injective {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ} {e : Fin r → V}
    (he : LinearIndependent Ω e) {T T' : Matrix (Fin r) (Fin r) Ω} (h : colFrame e T = colFrame e T') : T = T' := by sorry
