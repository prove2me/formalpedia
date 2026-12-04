-- Prove2me | Theorems.hex_e7.hex_d6.Thm_GlobalTheory_Mem_PreXModel_exists_primes
-- name    : GlobalTheory.Mem.PreXModel.exists_primes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:41:01.145562+00:00
-- url     : https://prove2.me/theorems/e7d61a1f-caad-527e-8835-0466db293974
-- title:
--   Pre XModel: exists primes
-- statement:
--   The Pre XModel construction uses the exists primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsPreDataDyadicFrame.lean#L56-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsPreDataDyadicFrame.lean#L56-L99

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelevelCoprimeOfModOne
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNonnegOfImagQuadratic
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_ff.hex_cd.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_MuParallel
import Definitions.hex_4b.hex_03.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPreDataDyadicFrame
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PreXModel
open Formalism.BasicNotions NumberField IsDedekindDomain

theorem GlobalTheory.Mem.PreXModel.exists_primes (hP : NormPrimes) (R : Ranks) (H : Host R) :
    ∃ (g : Fin 2 → ℕ) (π : Fin 2 → 𝓞 H.E) (p p' : ℕ), (∀ i, (g i).Prime) ∧ g 0 < g 1 ∧ g 1 < p ∧ p < p' ∧ p.Prime ∧ p'.Prime ∧
      p % 15 = 1 ∧ p' % 15 = 1 ∧ p % (H.QS * H.q * H.d) = 1 ∧ p' % (H.QS * H.q * H.d) = 1 ∧
      (∀ i, g i % (H.QS * H.q * H.d) = 1) ∧ (∀ i, (π i : H.E) ∈ H.K) ∧
      (∀ i, (π i : H.E) * H.conj (π i : H.E) = (g i : H.E)) ∧
      (∀ i, ((H.QS * H.q * H.d : ℕ) : 𝓞 H.E) ∣ π i - 1) ∧ 2 * R.f * R.k + 1 < g 0 ∧
      Disjoint (Formalism.CyclotomicNorms.BB R.r (g 0)) (Formalism.CyclotomicNorms.BB R.r (g 1)) ∧ 1 < H.QS * H.q * H.d := by sorry
