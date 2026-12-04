-- Prove2me | Theorems.hex_e3.hex_62.Thm_GlobalTheory_IdeleMapInjective_adeleMap_injective
-- name    : GlobalTheory.IdeleMapInjective.adeleMap_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:08.840193+00:00
-- url     : https://prove2.me/theorems/e362bbc5-a5b8-52de-bbb1-2003572a185d
-- title:
--   Idele Map Injective: adele Map injective
-- statement:
--   The Idele Map Injective construction uses the adele Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IdeleMapOfAlgebraMaximalRealSubfieldInjective.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IdeleMapOfAlgebraMaximalRealSubfieldInjective.lean#L8-L13

import Mathlib
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_d1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdeleMapOfAlgebraMaximalRealSubfieldInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.UnitaryHeckeBaseChange
open GlobalTheory GlobalTheory.IdeleMapInjective

theorem GlobalTheory.IdeleMapInjective.adeleMap_injective {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (h : IsCMExt F E σ) : Function.Injective (adeleMap F E) := by sorry
