-- Prove2me | Theorems.hex_e8.hex_38.Thm_Formalism_L2_Col_hs_extUH_last
-- name    : Formalism.L2.Col.hs_extUH_last
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T16:36:18.978239+00:00
-- url     : https://prove2.me/theorems/e8384b80-0ac1-5957-a070-ae6326c22d1b
-- title:
--   Col: hs ext UH last
-- statement:
--   The Col construction uses the hs ext UH last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HsExtUHLast.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HsExtUHLast.lean#L37-L45

import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.hs_extUH_last {N n : ℕ} (hN : N = n + 1) [NeZero N] (g : UF E n) (p : E) :
    (extUH hN g).1 (Pi.single (lastIdx N) p) = Pi.single (lastIdx N) p := by sorry
