-- Prove2me | Theorems.hex_e2.hex_ff.Thm_UpperTheory_V_K_tensTors
-- name    : UpperTheory.V.K.tensTors
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:47.787885+00:00
-- url     : https://prove2.me/theorems/e2ff7875-907b-5eb0-bd91-5f858aec525c
-- title:
--   K: tens Tors
-- statement:
--   The K construction uses the tens Tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TensTors.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TensTors.lean#L7-L39

import Mathlib
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_f6.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.TateLimit

theorem UpperTheory.V.K.tensTors :
    ∀ (l : ℕ) [Fact l.Prime] (H : Type) [AddCommGroup H] (x : ℤ_[l] ⊗[ℤ] H), IsOfFinAddOrder x → x ∈ LinearMap.range (LinearMap.lTensor ℤ_[l] (AddCommGroup.torsion H).subtype.toIntLinearMap) := by sorry
