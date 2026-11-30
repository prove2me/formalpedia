-- Prove2me | Theorems.hex_f4.hex_cb.Thm_Formalism_BasicNotions_InLoc_map_iff
-- name    : Formalism.BasicNotions.InLoc.map_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:23:55.565625+00:00
-- url     : https://prove2.me/theorems/f4cb4f66-eedd-529f-aca8-07525c4e6c1c
-- title:
--   In Loc: map iff
-- statement:
--   The In Loc construction uses the map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1467-L1476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1467-L1476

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

theorem Formalism.BasicNotions.InLoc.map_iff {K : Type} [Field K] [NumberField K] {V W : Type} [AddCommGroup V] [Module (𝓞 K) V]
    [AddCommGroup W] [Module (𝓞 K) W] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (ψ : V →ₗ[𝓞 K] W)
    (hψ : Function.Injective ψ) (A : Submodule (𝓞 K) V) (x : V) :
    InLoc w (A.map ψ) (ψ x) ↔ InLoc w A x := by sorry
