-- Prove2me | Theorems.hex_e1.hex_da.Thm_Formalism_IndefR_NX_natCast_not_mem_of_coprime_g
-- name    : Formalism.IndefR.NX.natCast_not_mem_of_coprime_g
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:41:49.521843+00:00
-- url     : https://prove2.me/theorems/e1dad7ab-455f-5623-8dce-d307dd74ce6d
-- title:
--   NX: nat Cast not mem of coprime g
-- statement:
--   The NX construction uses the nat Cast not mem of coprime g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/ImaginaryGeneratorMulDenominator.lean#L15-L27

import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.IndefR.NX.natCast_not_mem_of_coprime_g {P : Ideal (𝓞 E)} (hP : P ≠ ⊤) {g n : ℕ} (hg : ((g : ℕ) : 𝓞 E) ∈ P)
    (hc : Nat.Coprime n g) : ((n : ℕ) : 𝓞 E) ∉ P := by sorry
