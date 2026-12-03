-- Prove2me | Theorems.hex_f0.hex_44.Thm_Formalism_L2_DIV_PsiWeil_ne_one
-- name    : Formalism.L2.DIV.PsiWeil.ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:02:42.779479+00:00
-- url     : https://prove2.me/theorems/f04497f6-b629-5d43-a8f7-594baae74110
-- title:
--   Psi Weil: ne one
-- statement:
--   The Psi Weil construction uses the ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L62-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/PsiWeilOfAbsNorm.lean#L62-L82

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one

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

theorem Formalism.L2.DIV.PsiWeil.ne_one {Pg : Finset (Pl D.host.E)} {pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg}
    {ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL} (h : PsiWeil D Pg pl ψ) (kv : Σ k : Fin 2, D.nd.PlG k)
    (c : kP (pl kv).1) (hc : xiBar D (pl kv).1 * c = 1) : ψ (pl kv).1 ≠ 1 := by sorry
