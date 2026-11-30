-- Prove2me | Theorems.hex_eb.hex_48.Thm_Formalism_L2_DIV_pairVr_nondegenerate
-- name    : Formalism.L2.DIV.pairVr_nondegenerate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:30:14.053135+00:00
-- url     : https://prove2.me/theorems/eb4890b5-b090-5558-896e-6850bcd525a1
-- title:
--   DIV: pair Vr nondegenerate
-- statement:
--   The DIV construction uses the pair Vr nondegenerate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L56-L57

import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)
variable [StarRing K]

theorem Formalism.L2.DIV.pairVr_nondegenerate (J : Matrix (Fin n) (Fin n) E) (hJ : IsUnit J.det) : (pairVr emb lam J).Nondegenerate := by sorry
