-- Prove2me | Theorems.hex_ef.hex_52.Thm_Formalism_L2_Col_baseChange_le_of_le_eigSumOver
-- name    : Formalism.L2.Col.baseChange_le_of_le_eigSumOver
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:04.242868+00:00
-- url     : https://prove2.me/theorems/ef528a03-2b75-5878-a675-dccbc190cbf5
-- title:
--   Col: base Change le of le eig Sum Over
-- statement:
--   The Col construction uses the base Change le of le eig Sum Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L416-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L416-L420

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open TensorProduct
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type) [Field L] [Algebra K L]
variable {L} {op : I → End K V}

theorem Formalism.L2.Col.baseChange_le_of_le_eigSumOver {C : (I → L) → Prop} {p : Submodule K V}
    (h : p ≤ eigSumOver L op C) : p.baseChange L ≤ eigSum (opL L op) C := by sorry
