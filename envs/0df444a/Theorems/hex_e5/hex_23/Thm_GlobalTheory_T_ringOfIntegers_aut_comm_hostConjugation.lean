-- Prove2me | Theorems.hex_e5.hex_23.Thm_GlobalTheory_T_ringOfIntegers_aut_comm_hostConjugation
-- name    : GlobalTheory.T.ringOfIntegers_aut_comm_hostConjugation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:56:47.817057+00:00
-- url     : https://prove2.me/theorems/e523419b-0b88-5416-a4d6-0a4b47fe9ab0
-- title:
--   T: ring Of Integers aut comm host Conjugation
-- statement:
--   The T construction uses the ring Of Integers aut comm host Conjugation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingOfIntegersAutCommHostConjugationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingOfIntegersAutCommHostConjugationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersAutCommHostConjugation
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersAutCommHostConjugationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ringOfIntegers_aut_comm_hostConjugation : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (τ : 𝓞 E ≃+* 𝓞 E) (a : 𝓞 E), τ (H.bar a) = H.bar (τ a) := by sorry
