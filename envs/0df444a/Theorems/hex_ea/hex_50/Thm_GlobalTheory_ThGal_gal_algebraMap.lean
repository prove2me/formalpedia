-- Prove2me | Theorems.hex_ea.hex_50.Thm_GlobalTheory_ThGal_gal_algebraMap
-- name    : GlobalTheory.ThGal.gal_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:05:04.785855+00:00
-- url     : https://prove2.me/theorems/ea50f7a3-230b-56b9-bed3-591bfe6db86b
-- title:
--   Th Gal: gal algebra Map
-- statement:
--   The Th Gal construction uses the gal algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspFunctionalValueGalBEquivariant.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCuspFunctionalValueGalBEquivariant.lean#L17-L27

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueGalBEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThGal
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.ThGal.gal_algebraMap (X : Tower Ω ε) (s : Ω ≃ₐ[ℚ] Ω) (c : Ω) :
    X.gal s (algebraMap Ω X.K c) = algebraMap Ω X.K (s c) := by sorry
