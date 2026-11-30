-- Prove2me | Theorems.hex_e0.hex_e0.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_relMap_ev
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.relMap_ev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:41:53.419776+00:00
-- url     : https://prove2.me/theorems/e0e0f06e-5439-59d8-b461-f182a0f35e60
-- title:
--   ring Data Objects: rel Map ev
-- statement:
--   The ring Data Objects construction uses the rel Map ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/SpanSingle.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/SpanSingle.lean#L37-L46

import Definitions.hex_89.hex_d7.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_KerEqOfFactor
import Definitions.hex_38.hex_9e.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ExistsSigma
import Definitions.hex_e3.hex_4c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SpanSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.relMap_ev {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X' d : Type} [Fintype d]
    [DecidableEq d] (R' : Subalgebra O (X' → Matrix d d (FractionRing O))) (x' : X') {m g : Type}
    [Fintype m] [Fintype g] (P : Matrix m g R') (v : g → EvalSp O d R' x') (i : m) (a : d) :
    relMap (FractionRing O) (EvalSp O d R' x') P v i a =
      ∑ q, ∑ b, (P i q).1 x' a b * (v q b : FractionRing O) := by sorry
