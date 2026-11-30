-- Prove2me | Theorems.hex_df.hex_c7.Thm_SheetDecomposition_reForm_cont
-- name    : SheetDecomposition.reForm_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:12:14.65002+00:00
-- url     : https://prove2.me/theorems/dfc7e248-80e6-553d-b45c-11218418f588
-- title:
--   Sheet Decomposition: re Form cont
-- statement:
--   The Sheet Decomposition construction uses the re Form cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/LocInjA.lean#L106-L108

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem SheetDecomposition.reForm_cont {X : Type} [TopologicalSpace X] (R : X → RiemLat E g Λ) (hP : ∀ v, Continuous fun x => (R x).P v)
    (hH : Continuous fun x => (R x).Hm) (u v : Λ) : Continuous fun x => reForm (R x) u v := by sorry
