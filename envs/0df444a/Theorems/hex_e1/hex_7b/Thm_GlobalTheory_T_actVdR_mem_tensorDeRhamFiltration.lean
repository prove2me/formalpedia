-- Prove2me | Theorems.hex_e1.hex_7b.Thm_GlobalTheory_T_actVdR_mem_tensorDeRhamFiltration
-- name    : GlobalTheory.T.actVdR_mem_tensorDeRhamFiltration
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:49.160207+00:00
-- url     : https://prove2.me/theorems/e17b9239-a531-5086-81a0-dd9b5dc91be9
-- title:
--   T: act Vd R mem tensor De Rham Filtration
-- statement:
--   The T construction uses the act Vd R mem tensor De Rham Filtration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActVdRMemTensorDeRhamFiltrationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActVdRMemTensorDeRhamFiltrationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActVdRMemTensorDeRhamFiltration
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_ea.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActVdRMemTensorDeRhamFiltrationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.actVdR_mem_tensorDeRhamFiltration : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V) (a : ℤ) (g : ↥(GK K)) (y : V ⊗[ℚ_[l]] P.R.BdR), y ∈ FilV (P.PD K) (LL := ℚ_[l]) (V := V) a → actVdR (P.PD K) ρ g y ∈ FilV (P.PD K) (LL := ℚ_[l]) (V := V) a := by sorry
