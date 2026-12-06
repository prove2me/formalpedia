-- Prove2me | Theorems.hex_ee.hex_74.Thm_GlobalTheory_CuspType_conj_vecMulVec
-- name    : GlobalTheory.CuspType.conj_vecMulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:06.640684+00:00
-- url     : https://prove2.me/theorems/ee74ae4c-7381-5e8f-b0ea-63cc717e6b00
-- title:
--   Cusp Type: conj vec Mul Vec
-- statement:
--   The Cusp Type construction uses the conj vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSupercuspidalTypeCharacterZmodPow.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsSupercuspidalTypeCharacterZmodPow.lean#L60-L70

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_c2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixNoInvariantSubspaceFiniteFieldStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacquetModuleCoinvariantsSubsingletonOfCharConjStatement
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCongruenceKernelTraceCharacterStatement
import Definitions.hex_c9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmalStatement
import Definitions.hex_04.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnitStatement
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralUnitPairingOfIrreducibleReductionAStatement
import Definitions.hex_f3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruencePrimePowTorsionFreeStatement
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentRadicalFlagStabilizerStatement
import Definitions.hex_64.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSupercuspidalTypeCharacterZmodPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.ConjugateSelfDual GlobalTheory.Cong
open Matrix
open GlobalTheory GlobalTheory.CuspType
variable {R : Type} [CommRing R]

theorem GlobalTheory.CuspType.conj_vecMulVec {K : Type} [Field K] {a : ℕ} (W : Submodule K (Fin a → K))
    (g g' : Matrix (Fin a) (Fin a) K) (hgg' : g * g' = 1) (p q : Fin a → K)
    (hp : g *ᵥ p ∈ W) (hq : ∀ y, g *ᵥ y ∈ W → q ⬝ᵥ y = 0) :
    (∀ v, (g * vecMulVec p q * g') *ᵥ v ∈ W) ∧ ∀ v ∈ W, (g * vecMulVec p q * g') *ᵥ v = 0 := by sorry
