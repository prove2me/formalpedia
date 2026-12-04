-- Prove2me | Theorems.hex_f7.hex_ca.Thm_GlobalTheory_NormalCore_UnipMove_ebox_zero_sub
-- name    : GlobalTheory.NormalCore.UnipMove.ebox_zero_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:57:10.981226+00:00
-- url     : https://prove2.me/theorems/f7ca3a61-0562-5d32-b124-e396f7f28023
-- title:
--   Unip Move: ebox zero sub
-- statement:
--   The Unip Move construction uses the ebox zero sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L42-L45

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.UnipMove.ebox_zero_sub {m l : ℕ} {ϖ : kˣ} {X Y : Matrix (Fin m) (Fin l) k} {r : Fin m → Fin l → ℕ}
    (hX : X ∈ ebox ϖ 0 r) (hY : Y ∈ ebox ϖ 0 r) : X - Y ∈ ebox ϖ 0 r := by sorry
