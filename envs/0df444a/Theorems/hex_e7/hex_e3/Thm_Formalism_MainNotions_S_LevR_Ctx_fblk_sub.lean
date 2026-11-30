-- Prove2me | Theorems.hex_e7.hex_e3.Thm_Formalism_MainNotions_S_LevR_Ctx_fblk_sub
-- name    : Formalism.MainNotions.S.LevR.Ctx.fblk_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:42:49.698304+00:00
-- url     : https://prove2.me/theorems/e7e3064c-0b72-45f4-a497-88a255f2912a
-- title:
--   Ctx: fblk sub
-- statement:
--   The Ctx construction uses the fblk sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L476-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/WeightedMirrorLevelOperator.lean#L476-L477

import Definitions.hex_da.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliarySlotStates
import Definitions.hex_93.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedMirrorLevelOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
set_option linter.unusedVariables false
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LevR
open Formalism.QuantumDeterminants
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open Formalism.MainNotions.S.LevR.Ctx
variable {B : Base E} {r : ℕ} {C : Ctx B r} {SS : Fin B.k0 → (Fin (r + 1) → ℂ) → E →L[ℂ] E} {b : Bool}

theorem Formalism.MainNotions.S.LevR.Ctx.fblk_sub {n : ℕ} (K K' : Fin 2 → Fin 2 → C.FM n) :
    C.fblk K - C.fblk K' = C.fblk (fun i j => K i j - K' i j) := by sorry
