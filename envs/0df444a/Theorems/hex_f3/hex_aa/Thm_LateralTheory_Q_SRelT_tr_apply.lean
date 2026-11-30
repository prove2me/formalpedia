-- Prove2me | Theorems.hex_f3.hex_aa.Thm_LateralTheory_Q_SRelT_tr_apply
-- name    : LateralTheory.Q.SRelT.tr_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:58:24.086052+00:00
-- url     : https://prove2.me/theorems/f3aa4fb8-7ec9-58aa-8e33-811279a0ac3f
-- title:
--   SRel T: tr apply
-- statement:
--   The SRel T construction uses the tr apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean#L157-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SRelTPf.lean#L157-L157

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
variable (k : Type) [CommRing k] {G : Type} [Group G] {q : ℕ} [NeZero q] (p : G →* Multiplicative (ZMod q))

theorem LateralTheory.Q.SRelT.tr_apply (g : G) (F : ZMod q → k) (j : ZMod q) : tr k p g F j = F (j + Multiplicative.toAdd (p g)) := by sorry
