-- Prove2me | Theorems.hex_e6.hex_a2.Thm_Formalism_BasicNotions_SkeletonIndexLemmas_exists_fam_locP
-- name    : Formalism.BasicNotions.SkeletonIndexLemmas.exists_fam_locP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:28:03.647956+00:00
-- url     : https://prove2.me/theorems/e6a26b2f-4e80-5563-91a2-962256a1d5bf
-- title:
--   Skeleton Index Lemmas: exists fam loc P
-- statement:
--   The Skeleton Index Lemmas construction uses the exists fam loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L430-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L430-L454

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

theorem Formalism.BasicNotions.SkeletonIndexLemmas.exists_fam_locP (w : HeightOneSpectrum (𝓞 K)) {A : Submodule (𝓞 K) V} (hfg : A.FG) :
    ∃ a : Fin (Module.finrank K (Submodule.span K (A : Set V))) → V,
      LinearIndependent K a ∧ localization₂ w.asIdeal (latOf (K := K) a) = localization₂ w.asIdeal A := by sorry
