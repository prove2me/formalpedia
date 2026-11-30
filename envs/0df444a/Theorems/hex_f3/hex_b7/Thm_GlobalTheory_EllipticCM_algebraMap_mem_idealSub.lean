-- Prove2me | Theorems.hex_f3.hex_b7.Thm_GlobalTheory_EllipticCM_algebraMap_mem_idealSub
-- name    : GlobalTheory.EllipticCM.algebraMap_mem_idealSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:30:54.515317+00:00
-- url     : https://prove2.me/theorems/f3b7f2e3-7ba1-5d25-898a-69fc7099fb8f
-- title:
--   Elliptic CM: algebra Map mem ideal Sub
-- statement:
--   The Elliptic CM construction uses the algebra Map mem ideal Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L269-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L269-L271

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.EllipticCM
open WeierstrassCurve
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
omit [NumberField K]

theorem GlobalTheory.EllipticCM.algebraMap_mem_idealSub {𝔞 : FractionalIdeal (𝓞 K)⁰ K} {x : K} :
    algebraMap K ℂ x ∈ idealSub 𝔞 ↔ x ∈ 𝔞 := by sorry
