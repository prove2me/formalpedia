-- Prove2me | Theorems.hex_e4.hex_7a.Thm_GlobalTheory_CMVal_HatPlace_mem_hatO_of_val
-- name    : GlobalTheory.CMVal.HatPlace.mem_hatO_of_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:13.971054+00:00
-- url     : https://prove2.me/theorems/e47a6ce8-7704-559c-bf92-87bbbe803e35
-- title:
--   Hat Place: mem hat O of val
-- statement:
--   The Hat Place construction uses the mem hat O of val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompletedOrderIffPlacewise.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCompletedOrderIffPlacewise.lean#L45-L62

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ab.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplit
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.HatPlace
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CMVal.HatPlace.mem_hatO_of_val {c : Ideal (OF E)} (hc : c ≠ ⊥) {z : Af E} (hz : ∀ w : HeightOneSpectrum (𝓞 E), Valued.v (z w) ≤
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.map (algebraMap (OF E) (𝓞 E)) c) : ℤ))) : z ∈ hatO c := by sorry
