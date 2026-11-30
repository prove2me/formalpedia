-- Prove2me | Theorems.hex_e5.hex_ce.Thm_Formalism_L2_G_Pend_sum_block
-- name    : Formalism.L2.G.Pend.sum_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:56:20.816916+00:00
-- url     : https://prove2.me/theorems/e5ce6455-2454-49ad-bc6f-f5cf04a5cfcf
-- title:
--   Pend: sum block
-- statement:
--   The Pend construction uses the sum block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L368-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L368-L384

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))

theorem Formalism.L2.G.Pend.sum_block {M : Type} [AddCommMonoid M] (F : X.ZA j → M) (v : X.Pl) (s : Fin (X.G.P.n' v))
    (h0 : ∀ z : X.ZA j, (⟨z.1, z.2.1⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) ≠ ⟨v, s⟩ → F z = 0) :
    ∑ z, F z = ∑ a, ∑ b, F ⟨v, (s, a, b)⟩ := by sorry
