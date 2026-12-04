-- Prove2me | Theorems.hex_fd.hex_78.Thm_GlobalTheory_Pst_LetterDim_sum_finrank_letterHom
-- name    : GlobalTheory.Pst.LetterDim.sum_finrank_letterHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:34:02.665167+00:00
-- url     : https://prove2.me/theorems/fd78e003-d465-565a-a497-700fe9dce490
-- title:
--   Letter Dim: sum finrank letter Hom
-- statement:
--   The Letter Dim construction uses the sum finrank letter Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLetterHomComp.lean#L135-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinrankLetterHomComp.lean#L135-L172

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.Pst.LetterDim.sum_finrank_letterHom {k : Type} [Field k] [Algebra k L] [Algebra k U] [Algebra k F] [Algebra U F]
    [IsScalarTower k U F] [IsAlgClosed F] [FiniteDimensional k L] [Algebra.IsSeparable k L]
    [Module U D] [FiniteDimensional U D] (hm : ∀ (c : U) (x : D), c • x = m c x)
    (hk : ∀ (c : k) (x : D), m (algebraMap k U c) x = algebraMap k L c • x) :
    ∑ s : L →ₐ[k] F, finrank F ↥(letterHom m (s : L →+* F) (algebraMap U F)) = finrank U D := by sorry
