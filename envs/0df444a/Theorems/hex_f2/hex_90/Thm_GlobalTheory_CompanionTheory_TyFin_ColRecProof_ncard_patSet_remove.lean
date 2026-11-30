-- Prove2me | Theorems.hex_f2.hex_90.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_ncard_patSet_remove
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.ncard_patSet_remove
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:26:27.710718+00:00
-- url     : https://prove2.me/theorems/f2901b07-76a5-563c-9484-494f46c94b82
-- title:
--   Col Rec Proof: ncard pat Set remove
-- statement:
--   The Col Rec Proof construction uses the ncard pat Set remove property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L49-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L49-L73

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.ncard_patSet_remove {ι : Type} [Fintype ι] [DecidableEq ι] {Φ Φ' : ι → ι → Prop} {p q : ι}
    (hΦ : IsPat Φ) (hΦ' : IsPat Φ') (hiff : ∀ i j, Φ' i j ↔ Φ i j ∧ ¬ (i = p ∧ j = q)) (hpq : Φ p q) :
    (patSet K Φ).ncard = Fintype.card K * (patSet K Φ').ncard := by sorry
