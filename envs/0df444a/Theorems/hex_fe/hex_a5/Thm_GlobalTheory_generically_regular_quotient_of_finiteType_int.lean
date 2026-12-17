-- Prove2me | Theorems.hex_fe.hex_a5.Thm_GlobalTheory_generically_regular_quotient_of_finiteType_int
-- name    : GlobalTheory.generically_regular_quotient_of_finiteType_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:47:05.775913+00:00
-- url     : https://prove2.me/theorems/fea5fbf4-5184-5984-a62b-46292ff451f6
-- title:
--   Global Theory: generically regular quotient of finite Type int
-- statement:
--   The Global Theory construction uses the generically regular quotient of finite Type int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRegularQuotientNearPrimeFiniteTypeInt.lean#L8-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRegularQuotientNearPrimeFiniteTypeInt.lean#L8-L85

import Mathlib
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericallyRegularQuotientDominatingPrimeStatement
import Definitions.hex_1a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationQuotientComapEquiv
import Definitions.hex_7c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularQuotientNearPrimeFiniteTypeInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory

theorem GlobalTheory.generically_regular_quotient_of_finiteType_int :
    ∀ (B : Type) [CommRing B] [Algebra.FiniteType ℤ B] (p : Ideal B) [p.IsPrime], ∃ g, g ∉ p ∧
      ∀ (q : Ideal B) [q.IsPrime], p ≤ q → g ∉ q →
        IsRegularLocalRing (Localization.AtPrime q ⧸ p.map (algebraMap B (Localization.AtPrime q))) := by sorry
