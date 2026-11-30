-- Prove2me | Theorems.hex_e3.hex_5d.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_exists_nat_mul_mem
-- name    : Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_mul_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:07:50.704136+00:00
-- url     : https://prove2.me/theorems/e35d0dc3-0a79-5168-9fe3-f81e972d62d4
-- title:
--   Trace Integrality Alt: exists nat mul mem
-- statement:
--   The Trace Integrality Alt construction uses the exists nat mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/TauReduction/BlockGramReduction/MemIntegersOfMemIntAd.lean#L23-L32

import Definitions.hex_99.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_LatticeVectorsBoundedBelow
import Definitions.hex_1c.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MemIntegersOfMemIntAd
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_S6x5_exists_nat_mul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt

theorem Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.exists_nat_mul_mem {K : Type} [Field K] [NumberField K] (e : K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : K) * e ∈ (algebraMap (𝓞 K) K).range := by sorry
