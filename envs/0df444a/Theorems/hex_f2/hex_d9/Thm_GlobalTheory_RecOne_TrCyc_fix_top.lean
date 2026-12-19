-- Prove2me | Theorems.hex_f2.hex_d9.Thm_GlobalTheory_RecOne_TrCyc_fix_top
-- name    : GlobalTheory.RecOne.TrCyc.fix_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T18:10:19.825055+00:00
-- url     : https://prove2.me/theorems/f2d98eb0-6997-5e7c-a4c2-b089bf5702e0
-- title:
--   Tr Cyc: fix top
-- statement:
--   The Tr Cyc construction uses the fix top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataCyclotomicAlgebra.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAlmostDualTraceDataCyclotomicAlgebra.lean#L35-L41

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
import Theorems.hex_6a.hex_33.Thm_GlobalTheory_ValuationAlmostSeparation_fix_top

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

theorem GlobalTheory.RecOne.TrCyc.fix_top (H : Subgroup (G ℚ Ω)) : Fix Ω (⊤ : Subgroup H) = Fix Ω H := by sorry
