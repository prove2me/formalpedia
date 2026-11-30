-- Prove2me | Theorems.hex_f4.hex_3a.Thm_GlobalTheory_DeRhamDescent_finrank_fixed
-- name    : GlobalTheory.DeRhamDescent.finrank_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:34:26.084811+00:00
-- url     : https://prove2.me/theorems/f43a082e-9d9f-476b-8590-4c7e208cbe62
-- title:
--   De Rham Descent: finrank fixed
-- statement:
--   The De Rham Descent construction uses the finrank fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeRhamOfRestrictGaloisDescent.lean#L14-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeRhamOfRestrictGaloisDescent.lean#L14-L103

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_b3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescent
import Definitions.hex_fd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfRestrictGaloisDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.DeRhamDescent

theorem GlobalTheory.DeRhamDescent.finrank_fixed {R G M K L : Type} [Field R] [Group G] [AddCommGroup M] [Module R M]
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (A : G →* Module.End R M) (m : L →+* Module.End R M) (ε : G →* (L ≃ₐ[K] L))
    (hs : Function.Surjective ε) (hε : ∀ g a x, A g (m a x) = m (ε g a) (A g x))
    (D D' : Submodule R M) (hD : ∀ x, x ∈ D ↔ ∀ g, A g x = x)
    (hD' : ∀ x, x ∈ D' ↔ ∀ g, ε g = 1 → A g x = x) :
    Module.finrank R D' = Module.finrank K L * Module.finrank R D := by sorry
