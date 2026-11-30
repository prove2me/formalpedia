-- Prove2me | Theorems.hex_dc.hex_da.Thm_Formalism_L2_Forms_nfAll_shW
-- name    : Formalism.L2.Forms.nfAll_shW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:28:27.037803+00:00
-- url     : https://prove2.me/theorems/dcda1218-e8f3-477a-9c9f-e7fc35a49fe9
-- title:
--   Forms: nf All sh W
-- statement:
--   The Forms construction uses the nf All sh W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/DetShiftShW.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/DetShiftShW.lean#L43-L45

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_5d.hex_e0.Def_Formalism_LocalToGlobal_HermitianForms_DetShiftShW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions
variable {N : ℕ}

theorem Formalism.L2.Forms.nfAll_shW {ι : Type} [Fintype ι] (lam : ι → DomWeight N) (c : ι → ℤ)
    (p q : MvPolynomial (ι × Fin N × Fin N) ℂ) : nfAll (fun τ => shW (lam τ) (c τ)) p q = nfAll lam p q := by sorry
