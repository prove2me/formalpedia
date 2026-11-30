-- Prove2me | Theorems.hex_fd.hex_4a.Thm_GlobalTheory_FN_expanHom_injective
-- name    : GlobalTheory.FN.expanHom_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:26:03.613925+00:00
-- url     : https://prove2.me/theorems/fd4ac6ff-f2c0-5e85-aa33-54aa283e41f3
-- title:
--   FN: expan Hom injective
-- statement:
--   The FN construction uses the expan Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInjectiveCuspExpansionRingHom.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInjectiveCuspExpansionRingHom.lean#L53-L63

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_4b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspExpansionAtInfinityOfSomeLevelStatement
import Definitions.hex_59.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspExpansionAtInfinityPropertiesStatement
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableOfHasSomeLevelOverStatement
import Definitions.hex_cf.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularFunctionRingOverIffHasSomeLevelOverStatement
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInjectiveCuspExpansionRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
noncomputable section
open GlobalTheory GlobalTheory.FN
variable {Ω : Type} [Field Ω] (ε : Ω →+* ℂ)

theorem GlobalTheory.FN.expanHom_injective : Function.Injective (expanHom ε) := by sorry
