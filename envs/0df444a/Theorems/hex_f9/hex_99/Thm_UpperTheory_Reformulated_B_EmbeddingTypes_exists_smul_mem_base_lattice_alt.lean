-- Prove2me | Theorems.hex_f9.hex_99.Thm_UpperTheory_Reformulated_B_EmbeddingTypes_exists_smul_mem_base_lattice_alt
-- name    : UpperTheory.Reformulated.B.EmbeddingTypes.exists_smul_mem_base_lattice_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:27:49.300726+00:00
-- url     : https://prove2.me/theorems/f99934de-23c8-5762-9b1f-a83f0f1e12e4
-- title:
--   Embedding Types: exists smul mem base lattice alt
-- statement:
--   The Embedding Types construction uses the exists smul mem base lattice alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EmbeddingTypes.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EmbeddingTypes.lean#L18-L25

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_ee.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem UpperTheory.Reformulated.B.EmbeddingTypes.exists_smul_mem_base_lattice_alt :
    ∀ (D : Formalism.BasicNotions.D7) (j : ℕ) (y : (D.sp.W j).V),
    ∃ s ∈ nonZeroDivisors (NumberField.RingOfIntegers D.host.E),
      s • y ∈
        (D.sp.W
            j).L0 := by sorry
