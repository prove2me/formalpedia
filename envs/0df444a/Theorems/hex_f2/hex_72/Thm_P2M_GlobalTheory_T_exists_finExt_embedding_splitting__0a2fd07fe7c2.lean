-- Prove2me | Theorems.hex_f2.hex_72.Thm_P2M_GlobalTheory_T_exists_finExt_embedding_splitting__0a2fd07fe7c2
-- name    : P2M_GlobalTheory_T_exists_finExt_embedding_splitting__0a2fd07fe7c2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:09:09.681161+00:00
-- url     : https://prove2.me/theorems/f27267c0-2d3b-467b-bd71-b3b9d41eb8fb
-- title:
--   P2 M Global Theory T exists fin Ext embedding splitting  0a2fd07fe7c2: P2 M Global Theory T exists fin Ext embedding splitting  0a2fd07fe7c2
-- statement:
--   The P2 M Global Theory T exists fin Ext embedding splitting  0a2fd07fe7c2 construction uses the P2 M Global Theory T exists fin Ext embedding splitting  0a2fd07fe7c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFinExtEmbeddingSplittingStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFinExtEmbeddingSplittingStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExtEmbeddingSplitting
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ea.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExtEmbeddingSplittingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_finExt_embedding_splitting__0a2fd07fe7c2 : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL], ∃ LL' : FinExt l, Nonempty (LL →ₐ[ℚ_[l]] ↥LL'.1) ∧ Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL'.1) = finrank ℚ_[l] ↥K.1 ∧ Nat.card (↥(K0 K) →ₐ[ℚ_[l]] ↥LL'.1) = finrank ℚ_[l] ↥(K0 K) := by sorry

alias «GlobalTheory».«T».«exists_finExt_embedding_splitting'» := P2M_GlobalTheory_T_exists_finExt_embedding_splitting__0a2fd07fe7c2
