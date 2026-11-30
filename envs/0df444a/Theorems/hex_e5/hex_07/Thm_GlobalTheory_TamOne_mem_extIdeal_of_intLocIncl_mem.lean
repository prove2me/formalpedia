-- Prove2me | Theorems.hex_e5.hex_07.Thm_GlobalTheory_TamOne_mem_extIdeal_of_intLocIncl_mem
-- name    : GlobalTheory.TamOne.mem_extIdeal_of_intLocIncl_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:10:50.760474+00:00
-- url     : https://prove2.me/theorems/e507c384-fc7a-48ad-9dbe-c78d48f207a0
-- title:
--   Tam One: mem ext Ideal of int Loc Incl mem
-- statement:
--   The Tam One construction uses the mem ext Ideal of int Loc Incl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntegersQuotientSurjection.lean#L31-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntegersQuotientSurjection.lean#L31-L107

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_d2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntegersQuotientSurjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open scoped WithZero
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TamOne.mem_extIdeal_of_intLocIncl_mem (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (x : 𝓞 E)
    (hx : intLocIncl v x ∈ (extIdeal v).map (intLocIncl v)) : x ∈ extIdeal v := by sorry
