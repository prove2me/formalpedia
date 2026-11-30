-- Prove2me | Theorems.hex_de.hex_a7.Thm_P2M_Formalism_BasicNotions_D7_val_resChar__8b455eea9ebd
-- name    : P2M_Formalism_BasicNotions_D7_val_resChar__8b455eea9ebd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:15:59.738889+00:00
-- url     : https://prove2.me/theorems/dea71862-013e-53cb-9fa9-9cbc8b38d3bc
-- title:
--   P2 M Formalism Basic Notions D7 val res Char  8b455eea9ebd: P2 M Formalism Basic Notions D7 val res Char  8b455eea9ebd
-- statement:
--   The P2 M Formalism Basic Notions D7 val res Char  8b455eea9ebd construction uses the P2 M Formalism Basic Notions D7 val res Char  8b455eea9ebd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1037-L1051
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1037-L1051

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism.BasicNotions.D7

theorem P2M_Formalism_BasicNotions_D7_val_resChar__8b455eea9ebd (D : D7) (w : D.what₂.places.Pl) :
    (D.plEq w).valuation D.what₂.LL (algebraMap (𝓞 D.what₂.LL) D.what₂.LL ((D.what₂.places.resChar w : ℕ) : 𝓞 D.what₂.LL)) =
      WithZero.exp (-((D.what₂.places.ramIdx w : ℕ) : ℤ)) := by sorry

alias «Formalism».«BasicNotions».«D7».«val_resChar'» := P2M_Formalism_BasicNotions_D7_val_resChar__8b455eea9ebd
