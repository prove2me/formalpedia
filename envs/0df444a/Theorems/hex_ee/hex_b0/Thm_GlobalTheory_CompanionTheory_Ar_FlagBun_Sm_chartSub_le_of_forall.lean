-- Prove2me | Theorems.hex_ee.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_chartSub_le_of_forall
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.chartSub_le_of_forall
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:33:23.87304+00:00
-- url     : https://prove2.me/theorems/eeb0d964-0b74-4ef9-8404-4ece2f26fcfd
-- title:
--   Sm: chart Sub le of forall
-- statement:
--   The Sm construction uses the chart Sub le of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartFrameMatrixRegular.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartFrameMatrixRegular.lean#L14-L24

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_cc.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartFrameMatrixRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.chartSub_le_of_forall {F : Type} [Field F] {κ : Type} {x : κ → F} {c : κ} {T : Subring F}
    (h : ∀ j, x j / x c ∈ T) : chartSub x c ≤ T := by sorry
