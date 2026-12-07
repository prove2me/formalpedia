-- Prove2me | Theorems.hex_fe.hex_83.Thm_GlobalTheory_DelEps_WeilRes_mem_Dec_iff
-- name    : GlobalTheory.DelEps.WeilRes.mem_Dec_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:39.268912+00:00
-- url     : https://prove2.me/theorems/fe834681-8c5b-59ff-8c93-6ce9245f13e3
-- title:
--   Weil Res: mem Dec iff
-- statement:
--   The Weil Res construction uses the mem Dec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValSubLtIff.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValSubLtIff.lean#L16-L21

import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Definitions.hex_72.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BrauerDegreeZero_fefd58e19a2fa426
import Definitions.hex_57.hex_8b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalArtinExists_37bafa3bb51b2c3b
import Definitions.hex_73.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValSubLtIff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9a.hex_1b.Thm_GlobalTheory_WeilTransport_mem_Dec_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DelEps GlobalTheory.DelEps.WeilRes
open Pointwise
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.DelEps.WeilRes.mem_Dec_iff {F : Type} [Field F] [NumberField F] [Algebra F Ω] {A : ValuationSubring Ω} {σ : G F Ω} :
    σ ∈ Dec (F := F) A ↔ ∀ x, (σ x ∈ A ↔ x ∈ A) := by sorry
