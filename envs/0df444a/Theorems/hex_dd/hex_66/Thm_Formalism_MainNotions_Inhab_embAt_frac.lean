-- Prove2me | Theorems.hex_dd.hex_66.Thm_Formalism_MainNotions_Inhab_embAt_frac
-- name    : Formalism.MainNotions.Inhab.embAt_frac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:21:06.284451+00:00
-- url     : https://prove2.me/theorems/dd6634d5-d8d5-5aa7-9bbb-64ba85899872
-- title:
--   Inhab: emb At frac
-- statement:
--   The Inhab construction uses the emb At frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraEnt.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraEnt.lean#L88-L97

import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Definitions.hex_02.hex_7b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraEnt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain

theorem Formalism.MainNotions.Inhab.embAt_frac (D : D7) (hLL0 : ∀ x : D.what₂.LL, x ∈ D.LL0) (i : D.ntw.Tw) (x : D.LL0) (y z : D.ntw.O0 i)
    (h : D.ntw.emb0 i x * algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) z =
      algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y) :
    embAt D hLL0 i (x : D.what₂.LL) * algebraMap (D.ntw.Ok i 1) (FractionRing (D.ntw.Ok i 1))
        (algebraMap (D.ntw.O i) (D.ntw.Ok i 1) (algebraMap (D.ntw.O0 i) (D.ntw.O i) z)) =
      algebraMap (D.ntw.Ok i 1) (FractionRing (D.ntw.Ok i 1))
        (algebraMap (D.ntw.O i) (D.ntw.Ok i 1) (algebraMap (D.ntw.O0 i) (D.ntw.O i) y)) := by sorry
