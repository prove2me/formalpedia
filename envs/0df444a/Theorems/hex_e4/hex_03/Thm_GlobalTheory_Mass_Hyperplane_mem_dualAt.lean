-- Prove2me | Theorems.hex_e4.hex_03.Thm_GlobalTheory_Mass_Hyperplane_mem_dualAt
-- name    : GlobalTheory.Mass.Hyperplane.mem_dualAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:58:56.764823+00:00
-- url     : https://prove2.me/theorems/e403df6f-3388-490b-adf6-557ec56c36e3
-- title:
--   Hyperplane: mem dual At
-- statement:
--   The Hyperplane construction uses the mem dual At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarMemLocR.lean#L241-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StarMemLocR.lean#L241-L243

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]
variable {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem GlobalTheory.Mass.Hyperplane.mem_dualAt (h : V →ₗ⋆[K] V →ₗ[K] K) {P : Ideal (𝓞 K)} {M : Submodule (𝓞 K) V} {x : V} :
    x ∈ dualAt h P M ↔ ∀ y ∈ M, h y x ∈ locR (K := K) P := by sorry
