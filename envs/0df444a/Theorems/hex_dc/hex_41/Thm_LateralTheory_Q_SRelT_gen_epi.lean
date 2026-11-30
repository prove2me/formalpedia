-- Prove2me | Theorems.hex_dc.hex_41.Thm_LateralTheory_Q_SRelT_gen_epi
-- name    : LateralTheory.Q.SRelT.gen_epi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:56:19.16104+00:00
-- url     : https://prove2.me/theorems/dc41a40a-450b-5aef-bc7b-3d6fd7c8ed49
-- title:
--   SRel T: gen epi
-- statement:
--   The SRel T construction uses the gen epi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean#L112-L113

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
variable {k G : Type} [CommRing k] [Group G]

theorem LateralTheory.Q.SRelT.gen_epi {M N : ModuleCat k} (f : M ⟶ N) [Epi f] {a : ℕ} (h : Gen M a) : Gen N a := by sorry
