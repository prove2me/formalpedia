-- Prove2me | Theorems.hex_f7.hex_61.Thm_Formalism_L2_Col_mti_map_blockAct
-- name    : Formalism.L2.Col.mti_map_blockAct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:58:40.031863+00:00
-- url     : https://prove2.me/theorems/f761c1a9-a980-576e-8819-37b2125f862d
-- title:
--   Col: mti map block Act
-- statement:
--   The Col construction uses the mti map block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L153-L162

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.mti_map_blockAct (g : ι → Matrix (Fin n) (Fin n) K) (P : Pol K ι n) :
    map s (Formalism.GradedWeylDivisibility.blockAct K (n := n) g P) = Formalism.GradedWeylDivisibility.blockAct K' (n := n) (fun τ => (g τ).map s) (map s P) := by sorry
