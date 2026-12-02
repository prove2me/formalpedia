-- Prove2me | Theorems.hex_e5.hex_05.Thm_GlobalTheory_EtC_Gysin_Ht_cast_cast
-- name    : GlobalTheory.EtC.Gysin.Ht.cast_cast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:59.690669+00:00
-- url     : https://prove2.me/theorems/e50566ed-2b12-5246-9d98-da4e4d48c616
-- title:
--   Ht: cast cast
-- statement:
--   The Ht construction uses the cast cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PushWithIsTranspose.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PushWithIsTranspose.lean#L21-L23

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
import Definitions.hex_fd.hex_51.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PushWithIsTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Gysin
open GlobalTheory.EtC

theorem GlobalTheory.EtC.Gysin.Ht.cast_cast {q : ℕ} {E : Spc} {n i n' i' n'' i'' : ℤ} (hn : n = n') (hi : i = i') (hn' : n' = n'')
    (hi' : i' = i'') (x : Ht q E n i) : (x.cast hn hi).cast hn' hi' = x.cast (hn.trans hn') (hi.trans hi') := by sorry
