-- Prove2me | Theorems.hex_df.hex_05.Thm_GlobalTheory_T_exists_integral_eq_sum_zeta_pow_level_one
-- name    : GlobalTheory.T.exists_integral_eq_sum_zeta_pow_level_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:40:10.228946+00:00
-- url     : https://prove2.me/theorems/df0524b4-449e-592f-857e-c97d813a5d31
-- title:
--   T: exists integral eq sum zeta pow level one
-- statement:
--   The T construction uses the exists integral eq sum zeta pow level one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegersLevelOneEqSumZetaPowStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegersLevelOneEqSumZetaPowStatement.lean#L11-L12

import Mathlib
import Definitions.hex_a8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersLevelOneEqSumZetaPow
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_13.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersLevelOneEqSumZetaPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_integral_eq_sum_zeta_pow_level_one : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (ζ : Om l), IsPrimitiveRoot ζ l → ∀ α : Om l, α ∈ Ks K 1 → ‖α‖ ≤ 1 → ∃ y : Fin l → Om l, (∀ a, y a ∈ K0 K ∧ ‖y a‖ ≤ 1) ∧ α = ∑ a : Fin l, ζ ^ (a : ℕ) * y a := by sorry
