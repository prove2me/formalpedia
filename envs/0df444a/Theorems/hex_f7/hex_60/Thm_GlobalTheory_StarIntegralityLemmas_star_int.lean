-- Prove2me | Theorems.hex_f7.hex_60.Thm_GlobalTheory_StarIntegralityLemmas_star_int
-- name    : GlobalTheory.StarIntegralityLemmas.star_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:19:07.667302+00:00
-- url     : https://prove2.me/theorems/f760c631-51e4-5482-a930-5937a46fca8d
-- title:
--   Star Integrality Lemmas: star int
-- statement:
--   The Star Integrality Lemmas construction uses the star int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTerExtra.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTerExtra.lean#L9-L14

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_a0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.StarIntegralityLemmas

theorem GlobalTheory.StarIntegralityLemmas.star_int {K : Type} [Field K] [NumberField K] [StarRing K] (r : 𝓞 K) :
    ∃ r' : 𝓞 K, (r' : K) = star (r : K) := by sorry
