-- Prove2me | Theorems.hex_ee.hex_da.Thm_GlobalTheory_Published_SvN_int_mem_nhds
-- name    : GlobalTheory.Published.SvN.int_mem_nhds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T18:58:08.86557+00:00
-- url     : https://prove2.me/theorems/eeda3658-6a6e-4f1c-8421-3d4203f4ca46
-- title:
--   Sv N: int mem nhds
-- statement:
--   The Sv N construction uses the int mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/PlaneFormNondegenerate.lean#L386-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/PlaneFormNondegenerate.lean#L386-L387

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfPowClose
import Definitions.hex_65.hex_d7.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_PlaneFormNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.SvN
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.Published.SvN.int_mem_nhds : (𝒪[F] : Set F) ∈ 𝓝 (0 : F) := by sorry
