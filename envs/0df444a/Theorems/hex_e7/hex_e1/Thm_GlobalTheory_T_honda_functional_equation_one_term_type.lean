-- Prove2me | Theorems.hex_e7.hex_e1.Thm_GlobalTheory_T_honda_functional_equation_one_term_type
-- name    : GlobalTheory.T.honda_functional_equation_one_term_type
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:56:18.327577+00:00
-- url     : https://prove2.me/theorems/e7e13ca6-1e12-417d-9d83-5eb97d176e2b
-- title:
--   T: honda functional equation one term type
-- statement:
--   The T construction uses the honda functional equation one term type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermTypeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermTypeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_66.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFunctionalEquationOneTermType
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFunctionalEquationOneTermTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.honda_functional_equation_one_term_type : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (l : ℕ) (σ : K →+* K), Unr K l σ → ∀ (f e : K⟦X⟧), Formalism.L2.Th1.C.IsLogPair f e → ∀ c ε : K, ‖ε‖ = 1 → ε = c * (σ ^ 2) ε → CoefLe ‖(l : K)‖ (C (l : K) * f - C c * frobOp (σ ^ 2) (l ^ 2) 1 f) → CoefLe 1 (e.subst (C ε * ltLog K l)) := by sorry
