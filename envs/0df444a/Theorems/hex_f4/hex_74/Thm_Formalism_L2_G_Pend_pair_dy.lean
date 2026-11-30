-- Prove2me | Theorems.hex_f4.hex_74.Thm_Formalism_L2_G_Pend_pair_dy
-- name    : Formalism.L2.G.Pend.pair_dy
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:01:16.097933+00:00
-- url     : https://prove2.me/theorems/f47426aa-6c32-4ac2-b7ff-8ccde3dc66d1
-- title:
--   Pend: pair dy
-- statement:
--   The Pend construction uses the pair dy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L395-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L395-L403

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.pair_dy (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (i : ℕ)
    (t : Fin (NN X.G.P.m X.t j)) :
    ∑ a, algebraMap X.G.Kf (DA X Kc j) (x a i) * dyMat X Kc j v s a t =
      ∑ b, xd X Kc j v s x b i * yMat X Kc j v s b (Fin.castLE (NN_le X j) t) := by sorry
