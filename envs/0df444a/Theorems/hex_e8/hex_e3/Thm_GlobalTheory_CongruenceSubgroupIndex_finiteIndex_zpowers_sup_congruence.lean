-- Prove2me | Theorems.hex_e8.hex_e3.Thm_GlobalTheory_CongruenceSubgroupIndex_finiteIndex_zpowers_sup_congruence
-- name    : GlobalTheory.CongruenceSubgroupIndex.finiteIndex_zpowers_sup_congruence
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:38:45.729363+00:00
-- url     : https://prove2.me/theorems/e8e33734-34ff-5585-a136-d8e62f625291
-- title:
--   Congruence Subgroup Index: finite Index zpowers sup congruence
-- statement:
--   The Congruence Subgroup Index construction uses the finite Index zpowers sup congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteIndexZpowersSupCongruence.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteIndexZpowersSupCongruence.lean#L112-L115

import Mathlib
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexZpowersSupCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.CongruenceSubgroupIndex
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GlobalTheory.CongruenceSubgroupIndex.finiteIndex_zpowers_sup_congruence (γ : ValueGroupWithZero K) (hγ : γ ≤ 1) (h0 : γ ≠ 0) {x : Kˣ}
    (hx : GlobalTheory.SmGL.ord K x = 1) : (Subgroup.zpowers x ⊔ f0 γ hγ h0).FiniteIndex := by sorry
