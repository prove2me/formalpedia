-- Prove2me | Theorems.hex_e5.hex_b5.Thm_GlobalTheory_RecOne_TrCyc_orbit_finite
-- name    : GlobalTheory.RecOne.TrCyc.orbit_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T18:17:25.654072+00:00
-- url     : https://prove2.me/theorems/e5b54c22-d7d2-5d3c-bbff-92653b088b3f
-- title:
--   Tr Cyc: orbit finite
-- statement:
--   The Tr Cyc construction uses the orbit finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataCyclotomicAlgebra.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataCyclotomicAlgebra.lean#L21-L33

import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CosetRepresentativeTraceFixedProperties
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumMulCosetRepresentativeTraceEq
import Definitions.hex_64.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityOfNormalFiniteIndexSubgroup
import Definitions.hex_49.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalFiniteIndexFixing
import Definitions.hex_95.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataTowerUnionAdjoin
import Definitions.hex_b0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionInvariantRealValuationStatement
import Definitions.hex_2e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemInertiaInvariantsCyclotomicAlgebraIffStatement
import Definitions.hex_76.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxRootFixedFieldInertiaCyclotomicKernelStatement
import Definitions.hex_63.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlmostDualTraceDataCyclotomicAlgebra
import Theorems.hex_1a.hex_12.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_orbit
import Theorems.hex_3b.hex_da.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_orbit
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a1.hex_7e.Thm_GlobalTheory_ValuationAlmostSeparation_orbit_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
open GlobalTheory GlobalTheory.RecOne GlobalTheory.RecOne.TrCyc
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.RecOne.TrCyc.orbit_finite [Algebra.IsAlgebraic ℚ Ω] (H : Subgroup (G ℚ Ω)) (s : Ω) :
    (MulAction.orbit H s).Finite := by sorry
