-- Prove2me | Theorems.hex_e3.hex_f7.Thm_GlobalTheory_NormalCore_UnipMove_mem_ebox_iff_sub
-- name    : GlobalTheory.NormalCore.UnipMove.mem_ebox_iff_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:56:43.827848+00:00
-- url     : https://prove2.me/theorems/e3f739c2-6d03-5328-a485-f1a0d1ee88fd
-- title:
--   Unip Move: mem ebox iff sub
-- statement:
--   The Unip Move construction uses the mem ebox iff sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L29-L31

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

theorem GlobalTheory.NormalCore.UnipMove.mem_ebox_iff_sub {m l : ℕ} {ϖ : kˣ} {C X : Matrix (Fin m) (Fin l) k} {r : Fin m → Fin l → ℕ} :
    X ∈ ebox ϖ C r ↔ X - C ∈ ebox ϖ 0 r := by sorry
