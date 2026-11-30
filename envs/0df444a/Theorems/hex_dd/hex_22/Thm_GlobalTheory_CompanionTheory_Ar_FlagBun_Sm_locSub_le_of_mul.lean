-- Prove2me | Theorems.hex_dd.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_locSub_le_of_mul
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.locSub_le_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:55:12.278593+00:00
-- url     : https://prove2.me/theorems/dd22994f-ca08-44ef-ad80-790a8936cc66
-- title:
--   Sm: loc Sub le of mul
-- statement:
--   The Sm construction uses the loc Sub le of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagFramesGenericModelRight.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagFramesGenericModelRight.lean#L29-L37

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_6d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingPiecesSmoothStatement
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_d6.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChartStatement
import Definitions.hex_07.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartFrameMatrixRegularStatement
import Definitions.hex_3f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameMatricesRegularGenericStatement
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelRight
import Theorems.hex_49.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_ChartFrame_locSub_le_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.locSub_le_of_mul {F : Type} [Field F] {R : Subring F} {a b g : F} (hb : b ∈ R) (h : a * b = g) (hg : g ≠ 0) :
    locSub R a ≤ locSub R g := by sorry
