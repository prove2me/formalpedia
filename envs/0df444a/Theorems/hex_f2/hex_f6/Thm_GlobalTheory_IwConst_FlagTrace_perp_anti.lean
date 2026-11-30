-- Prove2me | Theorems.hex_f2.hex_f6.Thm_GlobalTheory_IwConst_FlagTrace_perp_anti
-- name    : GlobalTheory.IwConst.FlagTrace.perp_anti
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:03:26.804144+00:00
-- url     : https://prove2.me/theorems/f2f63cd4-ef3c-5326-b492-32191f201c30
-- title:
--   Flag Trace: perp anti
-- statement:
--   The Flag Trace construction uses the perp anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceLoweringMulKeepingIsotropicFlag.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceLoweringMulKeepingIsotropicFlag.lean#L19-L20

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_df.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceLoweringMulKeepingIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.FlagTrace
variable {n a : ℕ} {ε : Fin n → Bool} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.IwConst.FlagTrace.perp_anti {V V' : Submodule ℂ (Fin n → ℂ)} (h : V ≤ V') : perp ε V' ≤ perp ε V := by sorry
