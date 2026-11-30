-- Prove2me | Theorems.hex_eb.hex_88.Thm_GlobalTheory_CartanDiagSigns_reindex_unitary
-- name    : GlobalTheory.CartanDiagSigns.reindex_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:19.231651+00:00
-- url     : https://prove2.me/theorems/eb885443-3c9a-55e6-b129-e246162d12c0
-- title:
--   Cartan Diag Signs: reindex unitary
-- statement:
--   The Cartan Diag Signs construction uses the reindex unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CartanOffBlockSubmatrix.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CartanOffBlockSubmatrix.lean#L54-L63

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Definitions.hex_88.hex_53.Def_Formalism_LocalRingCardinality_SpanPowerMembership_SignSplitEquivInl
import Definitions.hex_32.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CartanOffBlockSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CartanDiagSigns
open Formalism.BasicNotions.Examples₂.CD

theorem GlobalTheory.CartanDiagSigns.reindex_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {A : Matrix m m ℂ} (hA : A ∈ Matrix.unitaryGroup m ℂ) :
    Matrix.reindex e e A ∈ Matrix.unitaryGroup n ℂ := by sorry
