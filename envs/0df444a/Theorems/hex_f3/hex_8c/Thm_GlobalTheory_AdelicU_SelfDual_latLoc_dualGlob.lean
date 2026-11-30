-- Prove2me | Theorems.hex_f3.hex_8c.Thm_GlobalTheory_AdelicU_SelfDual_latLoc_dualGlob
-- name    : GlobalTheory.AdelicU.SelfDual.latLoc_dualGlob
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:11:07.715681+00:00
-- url     : https://prove2.me/theorems/f38c3e16-00cd-59e5-8d1d-ca8741530be3
-- title:
--   Self Dual: lat Loc dual Glob
-- statement:
--   The Self Dual construction uses the lat Loc dual Glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L299-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L299-L304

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
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.AdelicU.SelfDual.latLoc_dualGlob (hJ : J.det ≠ 0) (hL : Submodule.IsLattice E L) (v : HeightOneSpectrum (𝓞 F)) :
    latLoc F (dualGlob σ J L) v = dualLoc σ J L v := by sorry
