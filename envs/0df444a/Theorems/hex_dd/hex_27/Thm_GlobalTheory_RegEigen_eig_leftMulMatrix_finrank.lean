-- Prove2me | Theorems.hex_dd.hex_27.Thm_GlobalTheory_RegEigen_eig_leftMulMatrix_finrank
-- name    : GlobalTheory.RegEigen.eig_leftMulMatrix_finrank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:54.453143+00:00
-- url     : https://prove2.me/theorems/dd27a545-11d4-442f-90a7-f606d265cf30
-- title:
--   Reg Eigen: eig left Mul Matrix finrank
-- statement:
--   The Reg Eigen construction uses the eig left Mul Matrix finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulEigenspaceFinrankOne.lean#L7-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftMulEigenspaceFinrankOne.lean#L7-L57

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulEigenspaceFinrankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.RegEigen

theorem GlobalTheory.RegEigen.eig_leftMulMatrix_finrank : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (R Λ : Type) [CommRing R] [CommRing Λ] [Algebra R Λ] (n : ℕ) (b : Module.Basis (Fin n) R Λ) (φ : R →+* O) (τ : Λ →+* O), τ.comp (algebraMap R Λ) = φ → Module.finrank C (eig C (fun a : Λ => ((Algebra.leftMulMatrix b a).transpose).map φ) τ) = 1 := by sorry
