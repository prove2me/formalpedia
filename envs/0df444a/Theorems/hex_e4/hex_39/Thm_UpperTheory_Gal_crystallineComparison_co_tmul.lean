-- Prove2me | Theorems.hex_e4.hex_39.Thm_UpperTheory_Gal_crystallineComparison_co_tmul
-- name    : UpperTheory.Gal.crystallineComparison.co_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:04:41.519011+00:00
-- url     : https://prove2.me/theorems/e439a0be-fbe7-5271-ae8e-21da49bb357e
-- title:
--   crystalline Comparison: co tmul
-- statement:
--   The crystalline Comparison construction uses the co tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/CommonModel.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/CommonModel.lean#L14-L15

import Mathlib
import Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
import Definitions.hex_f3.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_CommonModel
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison

theorem UpperTheory.Gal.crystallineComparison.co_tmul {F L B : Type} [Field F] [Field L] [Algebra F L] [CommRing B] [Algebra F B] {a : ℕ} (v : Fin a → L) (b : B) (i : Fin a) :
    co (v ⊗ₜ[F] b) i = v i ⊗ₜ[F] b := by sorry
