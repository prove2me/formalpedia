-- Prove2me | Theorems.hex_e3.hex_f5.Thm_Formalism_L2_G_Pend_LkB_same
-- name    : Formalism.L2.G.Pend.LkB_same
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:16:33.462076+00:00
-- url     : https://prove2.me/theorems/e3f54823-287b-521b-87c1-8a902308b81f
-- title:
--   Pend: Lk B same
-- statement:
--   The Pend construction uses the Lk B same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L321-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L321-L332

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

theorem Formalism.L2.G.Pend.LkB_same (y : X.ZA j) (a : Fin (NN X.G.P.m X.t j)) :
    LkB X Kc j B ⟨y.1, (y.2.1, a, y.2.2.2)⟩ y = cf X Kc j B y.1 y.2.1 a y.2.2.1 := by sorry
