-- Prove2me | Theorems.hex_eb.hex_7f.Thm_P2M_Formalism_IndefR_Fock_Alg_sum_mem__052d103427aa
-- name    : P2M_Formalism_IndefR_Fock_Alg_sum_mem__052d103427aa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:49:12.420063+00:00
-- url     : https://prove2.me/theorems/eb7f23e1-16a8-44bf-b345-b21644da6a10
-- title:
--   P2 M Formalism Indef R Fock Alg sum mem  052d103427aa: P2 M Formalism Indef R Fock Alg sum mem  052d103427aa
-- statement:
--   The P2 M Formalism Indef R Fock Alg sum mem  052d103427aa construction uses the P2 M Formalism Indef R Fock Alg sum mem  052d103427aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L214-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L214-L222

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}

theorem P2M_Formalism_IndefR_Fock_Alg_sum_mem__052d103427aa (h : IsCCR Sm aP aM) {β : Type} (S : Finset β) (c : β → ℂ) (f : β → X → ℂ)
    (hf : ∀ b ∈ S, f b ∈ Sm) : ∑ b ∈ S, c b • f b ∈ Sm := by sorry

alias «Formalism».«IndefR».«Fock».«Alg».«sum_mem'» := P2M_Formalism_IndefR_Fock_Alg_sum_mem__052d103427aa
