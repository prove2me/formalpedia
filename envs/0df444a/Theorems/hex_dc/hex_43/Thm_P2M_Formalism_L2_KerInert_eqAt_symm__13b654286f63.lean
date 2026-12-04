-- Prove2me | Theorems.hex_dc.hex_43.Thm_P2M_Formalism_L2_KerInert_eqAt_symm__13b654286f63
-- name    : P2M_Formalism_L2_KerInert_eqAt_symm__13b654286f63
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:40.966565+00:00
-- url     : https://prove2.me/theorems/dc43dd32-4f16-59c0-8b0c-50810faf07a9
-- title:
--   P2 M Formalism L2 Ker Inert eq At symm  13b654286f63: P2 M Formalism L2 Ker Inert eq At symm  13b654286f63
-- statement:
--   The P2 M Formalism L2 Ker Inert eq At symm  13b654286f63 construction uses the P2 M Formalism L2 Ker Inert eq At symm  13b654286f63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntAsm.lean#L10-L13

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker

theorem P2M_Formalism_L2_KerInert_eqAt_symm__13b654286f63 {D : D7} {p N : ℕ} {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    (h : EqAt D p L L₁) : EqAt D p L₁ L := by sorry

alias «Formalism».«L2».«KerInert».«eqAt_symm'» := P2M_Formalism_L2_KerInert_eqAt_symm__13b654286f63
