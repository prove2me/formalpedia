-- Prove2me | Theorems.hex_df.hex_bb.Thm_Formalism_L2_G_Pend_tau_det_dy
-- name    : Formalism.L2.G.Pend.tau_det_dy
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:12:52.318723+00:00
-- url     : https://prove2.me/theorems/dfbb567c-1595-5e24-9707-b32075d5de91
-- title:
--   Pend: tau det dy
-- statement:
--   The Pend construction uses the tau det dy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L571-L576
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L571-L576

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

theorem Formalism.L2.G.Pend.tau_det_dy (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    lamB X Kc j (fun v => (B v)⁻¹) (dyMat X Kc j v s).det = cD X Kc j (ec X Kc j B v s) * (dyMat X Kc j v s).det := by sorry
