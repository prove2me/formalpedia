-- Prove2me | Theorems.hex_ec.hex_a4.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_add__e26f1a430918
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_add__e26f1a430918
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:29:32.878164+00:00
-- url     : https://prove2.me/theorems/eca4ac69-2a25-5572-8da9-a2acd7ccaa82
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo add  e26f1a430918: P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo add  e26f1a430918
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo add  e26f1a430918 construction uses the P2 M Reciprocity Theory Chart Restriction DS dc is GKEndo add  e26f1a430918 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompB.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/DecompB.lean#L88-L96

import Definitions.hex_75.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Unitarize
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_7c.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompA
import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}
  {S : Submodule ℂ D} {dual : Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_add__e26f1a430918 {A B : Module.End ℂ (Fin n → D)} (hA : IsGKEndo dual ε σ E S A)
    (hB : IsGKEndo dual ε σ E S B) : IsGKEndo dual ε σ E S (A + B) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«dc_isGKEndo_add'» := P2M_ReciprocityTheory_ChartRestriction_DS_dc_isGKEndo_add__e26f1a430918
