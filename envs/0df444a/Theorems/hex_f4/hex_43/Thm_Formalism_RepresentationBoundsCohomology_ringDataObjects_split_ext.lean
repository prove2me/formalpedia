-- Prove2me | Theorems.hex_f4.hex_43.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_split_ext
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.split_ext
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:25:27.60105+00:00
-- url     : https://prove2.me/theorems/f443b4ff-db23-4aa6-a484-0125bc24da8b
-- title:
--   ring Data Objects: split ext
-- statement:
--   The ring Data Objects construction uses the split ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/LemmaFiveThreeExtensionOfModule.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/LemmaFiveThreeExtensionOfModule.lean#L14-L21

import Definitions.hex_d2.hex_fb.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_LemmaFiveThreeAnyResidueField
import Definitions.hex_6c.hex_5d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_AbsIrrOfSpan
import Definitions.hex_e3.hex_4c.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SpanSingle
import Definitions.hex_ac.hex_09.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_BigRes
import Definitions.hex_0a.hex_29.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_LemmaFiveThreeExtensionOfModule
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

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.split_ext {O : Type} [CommRing O] [IsDomain O] {F : Type} [Field F] (f : O →+* F)
    (hf : Function.Injective f) (P : Polynomial O)
    (h : (P.map (algebraMap O (FractionRing O))).Splits) : (P.map f).Splits := by sorry
