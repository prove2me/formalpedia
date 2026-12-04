-- Prove2me | Theorems.hex_ee.hex_f2.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_matrix_eq_of_comb
-- name    : GlobalTheory.NL.FrobeniusMatrixUniqueness.matrix_eq_of_comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:50:21.510489+00:00
-- url     : https://prove2.me/theorems/eef2bcdf-4b27-5c0f-a734-09951c1535e4
-- title:
--   Frobenius Matrix Uniqueness: matrix eq of comb
-- statement:
--   The Frobenius Matrix Uniqueness construction uses the matrix eq of comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachModuleUniquenessCharacterisation.lean#L33-L38

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobeniusMatrixUniqueness
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

theorem GlobalTheory.NL.FrobeniusMatrixUniqueness.matrix_eq_of_comb {b : Fin r → M} (hb : LinearIndependent R b) {P P' : Matrix (Fin r) (Fin r) R}
    (h : ∀ j, ∑ i, P i j • b i = ∑ i, P' i j • b i) : P = P' := by sorry
