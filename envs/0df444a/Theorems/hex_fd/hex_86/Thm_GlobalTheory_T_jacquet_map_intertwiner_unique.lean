-- Prove2me | Theorems.hex_fd.hex_86.Thm_GlobalTheory_T_jacquet_map_intertwiner_unique
-- name    : GlobalTheory.T.jacquet_map_intertwiner_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:47:59.995402+00:00
-- url     : https://prove2.me/theorems/fd86d4f1-c6bf-552b-9123-fa57ceff3393
-- title:
--   T: jacquet map intertwiner unique
-- statement:
--   The T construction uses the jacquet map intertwiner unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMapIntertwinerUniqueStatement.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMapIntertwinerUniqueStatement.lean#L8-L16

import Mathlib
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUnique
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_map_intertwiner_unique : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a b : ℕ) (α β : kˣ →* ℂˣ), GlobalTheory.KSplit.IsSmU α → GlobalTheory.KSplit.IsSmU β → b + 2 < a →
    ∀ φ φ' : GlobalTheory.KSplit.indSp a (b + 2) α β →ₗ[ℂ] GlobalTheory.KSplit.indSp a b α β,
      GlobalTheory.JacLine.IsJacMap a b α β (fun x => (β x : ℂ) * GlobalTheory.SplitFlip.apow x ((a : ℂ) / 2))
        (fun y => (β y : ℂ) * GlobalTheory.SplitFlip.apow y (-(a : ℂ) / 2)) φ →
      GlobalTheory.JacLine.IsJacMap a b α β (fun x => (β x : ℂ) * GlobalTheory.SplitFlip.apow x ((a : ℂ) / 2))
        (fun y => (β y : ℂ) * GlobalTheory.SplitFlip.apow y (-(a : ℂ) / 2)) φ' →
      φ = 0 ∨ ∃ c : ℂ, φ' = c • φ := by sorry
