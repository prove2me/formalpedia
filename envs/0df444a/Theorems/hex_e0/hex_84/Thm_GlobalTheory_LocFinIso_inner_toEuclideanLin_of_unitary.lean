-- Prove2me | Theorems.hex_e0.hex_84.Thm_GlobalTheory_LocFinIso_inner_toEuclideanLin_of_unitary
-- name    : GlobalTheory.LocFinIso.inner_toEuclideanLin_of_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:43:49.607775+00:00
-- url     : https://prove2.me/theorems/e08425c1-5548-5608-89a8-a9dc1271a90c
-- title:
--   Loc Fin Iso: inner to Euclidean Lin of unitary
-- statement:
--   The Loc Fin Iso construction uses the inner to Euclidean Lin of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeVectorMatrixCoefficients.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeVectorMatrixCoefficients.lean#L91-L98

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LocFinIso
open scoped InnerProductSpace

theorem GlobalTheory.LocFinIso.inner_toEuclideanLin_of_unitary {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin m) ℂ) (x y : EuclideanSpace ℂ (Fin m)) :
    ⟪Matrix.toEuclideanLin A x, Matrix.toEuclideanLin A y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
