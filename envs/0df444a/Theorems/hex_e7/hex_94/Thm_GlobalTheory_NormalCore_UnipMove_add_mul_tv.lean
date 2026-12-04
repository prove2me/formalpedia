-- Prove2me | Theorems.hex_e7.hex_94.Thm_GlobalTheory_NormalCore_UnipMove_add_mul_tv
-- name    : GlobalTheory.NormalCore.UnipMove.add_mul_tv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:54:59.819542+00:00
-- url     : https://prove2.me/theorems/e7943dd1-ae1e-555d-a5bb-8b61c358c369
-- title:
--   Unip Move: add mul tv
-- statement:
--   The Unip Move construction uses the add mul tv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L111-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L111-L117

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

theorem GlobalTheory.NormalCore.UnipMove.add_mul_tv {m l : ℕ} (P : Matrix (Fin m) (Fin l) k) (w : Fin m → k) (s : Fin l → k) (j₀ : Fin l)
    (hs0 : s j₀ = 0) : (P + vecMulVec w (Pi.single j₀ 1)) * (1 + vecMulVec (-s) (Pi.single j₀ 1)) =
      P + vecMulVec (w - P *ᵥ s) (Pi.single j₀ 1) := by sorry
