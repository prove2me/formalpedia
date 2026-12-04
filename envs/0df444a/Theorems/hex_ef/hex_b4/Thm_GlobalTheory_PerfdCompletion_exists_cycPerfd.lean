-- Prove2me | Theorems.hex_ef.hex_b4.Thm_GlobalTheory_PerfdCompletion_exists_cycPerfd
-- name    : GlobalTheory.PerfdCompletion.exists_cycPerfd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:08:52.540153+00:00
-- url     : https://prove2.me/theorems/efb42b92-4716-5ad6-a8bf-fbc1fcaec00a
-- title:
--   Perfd Completion: exists cyc Perfd
-- statement:
--   The Perfd Completion construction uses the exists cyc Perfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCycPerfd.lean#L56-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCycPerfd.lean#L56-L143

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_ff.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOne
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEqStatement
import Definitions.hex_a0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletionStatement
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectoidTowerSurjectiveStatement
import Definitions.hex_81.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltUntiltDividesPowStatement
import Definitions.hex_26.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguishedStatement
import Definitions.hex_13.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffXiEqRootSubOnePowStatement
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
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
open Ideal WittVector
open GlobalTheory GlobalTheory.PerfdCompletion

theorem GlobalTheory.PerfdCompletion.exists_cycPerfd : ∀ (p : ℕ) [Fact p.Prime] (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [IsAlgClosed K] [CharZero K] [Algebra A K] [IsFractionRing A K], ¬ IsUnit (p : A) → ∀ ζ : ℕ → A, (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) → (∀ n, ζ (n + 1) ^ p = ζ n) → ∃ (S : GlobalTheory.Published.CycPerfd p) (e : AdicCompletion (Ideal.span {(p : A)}) A ≃+* S.R), ∀ n, GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.zeta S.ε n = e (algebraMap A _ (ζ n)) := by sorry
