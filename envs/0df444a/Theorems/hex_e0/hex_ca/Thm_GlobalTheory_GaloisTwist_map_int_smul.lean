-- Prove2me | Theorems.hex_e0.hex_ca.Thm_GlobalTheory_GaloisTwist_map_int_smul
-- name    : GlobalTheory.GaloisTwist.map_int_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:41:04.75274+00:00
-- url     : https://prove2.me/theorems/e0ca5ddd-7197-54ce-baad-872f627db12e
-- title:
--   Galois Twist: map int smul
-- statement:
--   The Galois Twist construction uses the map int smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSelfDualPairGaloisConjugateHomLattice.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSelfDualPairGaloisConjugateHomLattice.lean#L32-L35

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7c.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_KcDiffSmulMem
import Definitions.hex_1a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.GaloisTwist
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.GaloisTwist.map_int_smul (σ : E ≃ₐ[ℚ] E) {N N' : ℕ} (r : 𝓞 E) (A : Matrix (Fin N') (Fin N) E) :
    (r • A).map σ = (σ • r) • A.map σ := by sorry
