-- Prove2me | Theorems.hex_dc.hex_ed.Thm_Formalism_BasicNotions_FBC_length_ne_top_of_smul
-- name    : Formalism.BasicNotions.FBC.length_ne_top_of_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:46.397802+00:00
-- url     : https://prove2.me/theorems/dcedf565-1e37-5201-9ba9-1e6c03694a46
-- title:
--   FBC: length ne top of smul
-- statement:
--   The FBC construction uses the length ne top of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L781-L812
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L781-L812

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
open IsDedekindDomain IsDiscreteValuationRing

theorem Formalism.BasicNotions.FBC.length_ne_top_of_smul {O Q : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup Q]
    [Module O Q] [Module.Finite O Q] (t : O) (ht : t ≠ 0) (h : ∀ q : Q, t • q = 0) : Module.length O Q ≠ ⊤ := by sorry
