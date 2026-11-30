-- Prove2me | Theorems.hex_f3.hex_12.Thm_GlobalTheory_T_exists_towerUnion_qDerivation_modIntegralClosure
-- name    : GlobalTheory.T.exists_towerUnion_qDerivation_modIntegralClosure
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:30.394734+00:00
-- url     : https://prove2.me/theorems/f312d08f-e339-5f4d-afcd-e72aee62d327
-- title:
--   T: exists tower Union q Derivation mod Integral Closure
-- statement:
--   The T construction uses the exists tower Union q Derivation mod Integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTowerUnionQDerivationModIntegralClosureStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTowerUnionQDerivationModIntegralClosureStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionQDerivationModIntegralClosure
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_9f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionQDerivationModIntegralClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_towerUnion_qDerivation_modIntegralClosure : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω), ∃ D : (integralClosure (O0 p) Ω) → Frac p Ω, IsDerOn (towerAlg T) D ∧ ∀ m : ℕ, D (zS T m) = 0 ∧ D (qS T m) = Submodule.Quotient.mk (T.qq m / (p : Ω) ^ m) := by sorry
