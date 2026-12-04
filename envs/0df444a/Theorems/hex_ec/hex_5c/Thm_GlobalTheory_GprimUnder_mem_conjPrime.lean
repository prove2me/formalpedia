-- Prove2me | Theorems.hex_ec.hex_5c.Thm_GlobalTheory_GprimUnder_mem_conjPrime
-- name    : GlobalTheory.GprimUnder.mem_conjPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:02:51.954888+00:00
-- url     : https://prove2.me/theorems/ec5cdc9a-64a2-5e48-8340-ec08b8e96f4e
-- title:
--   Gprim Under: mem conj Prime
-- statement:
--   The Gprim Under construction uses the mem conj Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTypePrimeUnderEq.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTypePrimeUnderEq.lean#L45-L46

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_01.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTypePrimeUnderEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.GprimUnder

theorem GlobalTheory.GprimUnder.mem_conjPrime (X : Fields) (P : HeightOneSpectrum (𝓞 X.E)) (a : 𝓞 X.E) :
    a ∈ (conjPrime X P).asIdeal ↔ X.conjO a ∈ P.asIdeal := by sorry
