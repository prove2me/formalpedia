-- Prove2me | Theorems.hex_dd.hex_1a.Thm_GlobalTheory_T_isSemistable_of_invertible_periodMatrix_semistableRing
-- name    : GlobalTheory.T.isSemistable_of_invertible_periodMatrix_semistableRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:07:18.00098+00:00
-- url     : https://prove2.me/theorems/dd1aa5de-86b7-5970-ae37-c836d46dfa88
-- title:
--   T: is Semistable of invertible period Matrix semistable Ring
-- statement:
--   The T construction uses the is Semistable of invertible period Matrix semistable Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemistableOfInvertiblePeriodMatrixSemistableRiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemistableOfInvertiblePeriodMatrixSemistableRiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableOfInvertiblePeriodMatrixSemistableRi
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_a7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableOfInvertiblePeriodMatrixSemistableRiStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSemistable_of_invertible_periodMatrix_semistableRing : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (b : Module.Basis n ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK K) V) (Q : GL n (Bst P)), (∀ g : ↥(GK K), (LinearMap.toMatrix b b (ρ g)).map (algebraMap ℚ_[l] (Bst P)) * (Q : Matrix n n (Bst P)).map (actSt P (g : GQ l)) = Q) → IsSst P ρ := by sorry
