-- Prove2me | Theorems.hex_fa.hex_37.Thm_Formalism_MainNotions_SumRepresentations_inj_of_scalars
-- name    : Formalism.MainNotions.SumRepresentations.inj_of_scalars
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:35:21.157784+00:00
-- url     : https://prove2.me/theorems/fa374e03-ea3a-5fdd-92c9-e98e46251ee3
-- title:
--   Sum Representations: inj of scalars
-- statement:
--   The Sum Representations construction uses the inj of scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1491-L1517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L1491-L1517

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology

theorem Formalism.MainNotions.SumRepresentations.inj_of_scalars {ι : Type} [DecidableEq ι] {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (θ : V →ₗ[ℂ] W) (θ' : W →ₗ[ℂ] V) (M : ι → Submodule ℂ V)
    (hind : iSupIndep M) (htop : iSup M = ⊤)
    (hl : ∀ σ, ∃ lam : ℂ, lam ≠ 0 ∧ ∀ f ∈ M σ, θ' (θ f) = lam • f) : Function.Injective θ := by sorry
