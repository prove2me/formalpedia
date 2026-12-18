-- Prove2me | Theorems.hex_db.hex_df.Thm_GlobalTheory_FrobFilt_noEmb_of_shortExact
-- name    : GlobalTheory.FrobFilt.noEmb_of_shortExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:52:27.713358+00:00
-- url     : https://prove2.me/theorems/dbdf357b-ecf9-5b03-8d46-632fb20ff639
-- title:
--   Frob Filt: no Emb of short Exact
-- statement:
--   The Frob Filt construction uses the no Emb of short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoEmbeddingExtensionClosed.lean#L26-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NoEmbeddingExtensionClosed.lean#L26-L53

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_1c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoEmbeddingExtensionClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobFilt

theorem GlobalTheory.FrobFilt.noEmb_of_shortExact (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B : GlobalTheory.Vert.Model O) (S : ShortComplex B.X.Modules) (hS : S.ShortExact)
    (h₁ : NoEmb B S.X₁) (h₃ : NoEmb B S.X₃) : NoEmb B S.X₂ := by sorry
