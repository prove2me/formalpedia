-- Prove2me | Theorems.hex_f2.hex_01.Thm_GlobalTheory_CompanionTheory_TyFinJacquet_refine_surjective
-- name    : GlobalTheory.CompanionTheory.TyFinJacquet.refine_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T12:18:38.075422+00:00
-- url     : https://prove2.me/theorems/f2010e7f-5b2b-4355-8ec5-bdc32259df40
-- title:
--   Ty Fin Jacquet: refine surjective
-- statement:
--   The Ty Fin Jacquet construction uses the refine surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetModuleAll.lean#L210-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetModuleAll.lean#L210-L232

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_72.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSimpleAllStatement
import Definitions.hex_db.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleIffIrreducibleStatement
import Definitions.hex_c0.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinJacquet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}
variable (b : ι → Fin s) (c : Fin s) {t : ℕ} (b₁ : {i // b i = c} → Fin t) (ht : 1 ≤ t)

theorem GlobalTheory.CompanionTheory.TyFinJacquet.refine_surjective (hb : Function.Surjective b) (hb₁ : Function.Surjective b₁) :
    Function.Surjective (refine b c b₁ ht) := by sorry
