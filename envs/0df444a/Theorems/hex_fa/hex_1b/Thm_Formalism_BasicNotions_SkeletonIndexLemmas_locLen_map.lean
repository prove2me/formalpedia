-- Prove2me | Theorems.hex_fa.hex_1b.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_locLen_map
-- name    : Formalism.BasicNotions.SkeletonIndexLemmas.locLen_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:23:57.658079+00:00
-- url     : https://prove2.me/theorems/fa1ba735-120f-5509-9e16-91b266651e2e
-- title:
--   Skeleton Index Lemmas: loc Len map
-- statement:
--   The Skeleton Index Lemmas construction uses the loc Len map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L340-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L340-L356

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.SkeletonIndexLemmas
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
open scoped Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {V' : Type} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']

theorem Formalism.BasicNotions.SkeletonIndexLemmas.locLen_map (w : HeightOneSpectrum (𝓞 K)) (f : V →ₗ[K] V') (hf : Function.Injective f)
    (A C : Submodule (𝓞 K) V) :
    locLen w.asIdeal (A.map (f.restrictScalars (𝓞 K))) (C.map (f.restrictScalars (𝓞 K))) = locLen w.asIdeal A C := by sorry
