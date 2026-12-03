-- Prove2me | Theorems.hex_e5.hex_2b.Thm_Formalism_L2_DIV_psiWeil_iff
-- name    : Formalism.L2.DIV.psiWeil_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:25.296605+00:00
-- url     : https://prove2.me/theorems/e52bbefb-89d2-5c5c-ab8b-9b78e98b409a
-- title:
--   DIV: psi Weil iff
-- statement:
--   The DIV construction uses the psi Weil iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L31-L47

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7)

theorem Formalism.L2.DIV.psiWeil_iff (Pg : Finset (Pl D.host.E)) (pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg)
    (res : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1))
    (ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL) :
    PsiWeil D Pg pl ψ ↔ ∀ kv (c : kP (pl kv).1), D.what₂.embLL (ψ (pl kv).1 c) = psiTxt D (res kv) c := by sorry
