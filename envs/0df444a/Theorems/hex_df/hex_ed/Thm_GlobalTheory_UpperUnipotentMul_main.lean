-- Prove2me | Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
-- name    : GlobalTheory.UpperUnipotentMul.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:36:03.251468+00:00
-- url     : https://prove2.me/theorems/dfed1e21-d91f-4c3d-8cf0-0ca5e28fa403
-- title:
--   Upper Unipotent Mul: main
-- statement:
--   The Upper Unipotent Mul construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUpUniMul.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUpUniMul.lean#L25-L27

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UpperUnipotentMul
open Matrix

theorem GlobalTheory.UpperUnipotentMul.main : ∀ {K : Type} [inst : Field K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K},
    Formalism.MainNotions.S.IsUpUni A → Formalism.MainNotions.S.IsUpUni B → Formalism.MainNotions.S.IsUpUni (A * B) := by sorry
