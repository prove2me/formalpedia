-- Prove2me | Theorems.hex_ea.hex_20.Thm_Formalism_L2_KerInert_RepFrob_twTK_alg
-- name    : Formalism.L2.KerInert.RepFrob.twTK_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:54:31.404488+00:00
-- url     : https://prove2.me/theorems/ea20fb85-ac01-5939-bf35-7d053ef4c4bc
-- title:
--   Rep Frob: tw TK alg
-- statement:
--   The Rep Frob construction uses the tw TK alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean#L198-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean#L198-L199

import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Definitions.hex_6c.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrob
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.KerInert.RepFrame
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]
variable (X : Sys p) (E : Formalism.L2.G.Pend.CEmbC X.G)

theorem Formalism.L2.KerInert.RepFrob.twTK_alg (v : X.Pl) (t : ℕ) (x : X.G.P.W v) :
    twTK X E v t (algebraMap (X.G.P.W v) (X.G.P.Qq v) x) = wK p ((sigW p)^[t] (E.rd v x)) := by sorry
