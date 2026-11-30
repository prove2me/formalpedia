-- Prove2me | Theorems.hex_f4.hex_3d.Thm_GlobalTheory_AdelicU_SelfDual_hform_col
-- name    : GlobalTheory.AdelicU.SelfDual.hform_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:51:17.558148+00:00
-- url     : https://prove2.me/theorems/f43df0b7-6d19-5927-8955-e4e2d504afa9
-- title:
--   Self Dual: hform col
-- statement:
--   The Self Dual construction uses the hform col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L191-L196

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
omit [NumberField E]
variable {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E} {Φ : Matrix (Fin k) (Fin n) E}

theorem GlobalTheory.AdelicU.SelfDual.hform_col {A : Type} [CommRing A] (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A)
    (S : Matrix (Fin n) (Fin k) A) (j : Fin k) (y : Fin n → A) :
    hform σ J (fun i => S i j) y = (((S.map σ)ᵀ * J) *ᵥ y) j := by sorry
