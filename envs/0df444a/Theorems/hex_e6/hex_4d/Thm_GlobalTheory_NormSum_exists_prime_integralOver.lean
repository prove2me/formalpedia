-- Prove2me | Theorems.hex_e6.hex_4d.Thm_GlobalTheory_NormSum_exists_prime_integralOver
-- name    : GlobalTheory.NormSum.exists_prime_integralOver
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:32:14.498645+00:00
-- url     : https://prove2.me/theorems/e64d9b71-6d8e-510a-9331-72b3f07e6e82
-- title:
--   Norm Sum: exists prime integral Over
-- statement:
--   The Norm Sum construction uses the exists prime integral Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeIsIntegralOverStandardLatticeStabilis.lean#L54-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeIsIntegralOverStandardLatticeStabilis.lean#L54-L79

import Mathlib
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_83.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeIsIntegralOverStandardLatticeStabilis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped TensorProduct
open GlobalTheory.NormSum.IntOver GlobalTheory.NormSum.RepAt GlobalTheory.NormSum.PtsMem

theorem GlobalTheory.NormSum.exists_prime_integralOver :
    ∀ (D : Formalism.BasicNotions.D7) (N : ℕ) (h : ↥(Formalism.MainNotions.StandardLatticesGL3.GA D N)), ∃ p : ℕ, p.Prime ∧ GlobalTheory.NormSum.IntegralOver D p h := by sorry
