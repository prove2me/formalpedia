-- Prove2me | Theorems.hex_ea.hex_a0.Thm_BaseChangeColon_evL_mul_X
-- name    : BaseChangeColon.evL_mul_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:24:45.235517+00:00
-- url     : https://prove2.me/theorems/eaa0848b-6986-475c-9cb1-3582b5532919
-- title:
--   Base Change Colon: ev L mul X
-- statement:
--   The Base Change Colon construction uses the ev L mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L60-L66

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}

theorem BaseChangeColon.evL_mul_X (n : List G → ℝ) (hp : ∀ l l', l.Perm l' → n l = n l') (cls : σ → G)
    (H : MvPolynomial σ ℝ) (i : σ) (Q : List G) :
    evL (fun μ => n ((μ.toMultiset.map cls).toList ++ Q)) (H * X i) =
      evL (fun μ => n ((μ.toMultiset.map cls).toList ++ (cls i :: Q))) H := by sorry
