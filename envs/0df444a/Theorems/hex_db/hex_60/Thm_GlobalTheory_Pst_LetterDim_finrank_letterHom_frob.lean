-- Prove2me | Theorems.hex_db.hex_60.Thm_GlobalTheory_Pst_LetterDim_finrank_letterHom_frob
-- name    : GlobalTheory.Pst.LetterDim.finrank_letterHom_frob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:33:53.958942+00:00
-- url     : https://prove2.me/theorems/db60e3e3-7d47-52aa-a861-9e968175c3b2
-- title:
--   Letter Dim: finrank letter Hom frob
-- statement:
--   The Letter Dim construction uses the finrank letter Hom frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLetterHomComp.lean#L64-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLetterHomComp.lean#L64-L85

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.LetterDim
variable {L U D : Type} [Field L] [Field U] [AddCommGroup D] [Module L D] (m : U →+* End L D)
  {F : Type} [Field F]

theorem GlobalTheory.Pst.LetterDim.finrank_letterHom_frob (φ : End L D) (hφ : Function.Bijective φ) (σ : U → U)
    (hσ : ∀ c, φ * m c = m (σ c) * φ) (hσ' : Function.Surjective σ) (s : L →+* F) (τ τ' : U →+* F)
    (hτ : ∀ c, τ' c = τ (σ c)) :
    finrank F ↥(letterHom m s τ) = finrank F ↥(letterHom m s τ') := by sorry
