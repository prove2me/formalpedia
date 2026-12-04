-- Prove2me | Theorems.hex_e4.hex_fb.Thm_GlobalTheory_PMon_inv_periodMatrix_map_mul_eq_inv
-- name    : GlobalTheory.PMon.inv_periodMatrix_map_mul_eq_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:16.910584+00:00
-- url     : https://prove2.me/theorems/e4fb7a8e-1d07-5dde-b645-1e9ed1cd64c7
-- title:
--   PMon: inv period Matrix map mul eq inv
-- statement:
--   The PMon construction uses the inv period Matrix map mul eq inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixHomPeriodMatrixSemistable.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixHomPeriodMatrixSemistable.lean#L14-L26

import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KroneckerTransposeMulVec
import Definitions.hex_86.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomPeriodMatrixSemistable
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
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.inv_periodMatrix_map_mul_eq_inv {S T : Type*} [CommRing S] [CommRing T] {b : Type*} [Fintype b] [DecidableEq b]
    (k : S →+* T) (σ : T →+* T) (r : GL b S) (Q : GL b T)
    (h : (r : Matrix b b S).map k * (Q : Matrix b b T).map σ = Q) :
    ((Q⁻¹ : GL b T) : Matrix b b T).map σ * ((r⁻¹ : GL b S) : Matrix b b S).map k = ((Q⁻¹ : GL b T) : Matrix b b T) := by sorry
