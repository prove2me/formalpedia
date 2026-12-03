-- Prove2me | Theorems.hex_fa.hex_d6.Thm_Formalism_L2_Col_exists_le_maxGen
-- name    : Formalism.L2.Col.exists_le_maxGen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:05.861391+00:00
-- url     : https://prove2.me/theorems/fad63f79-5eed-531b-b2cf-a1e0d62e0437
-- title:
--   Col: exists le max Gen
-- statement:
--   The Col construction uses the exists le max Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L265-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L265-L284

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
variable {O K V I : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
variable {op : I → End K V}

theorem Formalism.L2.Col.exists_le_maxGen (hc : PairComm op) (x : I → K) (t : hAlg O op) :
    ∃ μ, eigAt op x ≤ (t : End K V).maxGenEigenspace μ := by sorry
