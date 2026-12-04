-- Prove2me | Theorems.hex_fa.hex_cd.Thm_GlobalTheory_CompanionTheory_Published_Rd_PurityModel_iff_two_le
-- name    : GlobalTheory.CompanionTheory.Published.Rd.PurityModel.iff_two_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:54.677691+00:00
-- url     : https://prove2.me/theorems/facd1904-5762-5547-9177-3084e7ef953e
-- title:
--   Purity Model: iff two le
-- statement:
--   The Purity Model construction uses the iff two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/HasInfCharOfIsRegAlg.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/PublishedTheorems/PublishedGlobalResults/HasInfCharOfIsRegAlg.lean#L127-L135

import Mathlib
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_RegularAlgebraicPurity
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Definitions.hex_6a.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEqMulMultOfUnits
import Definitions.hex_f1.hex_fc.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_HasInfCharOfIsRegAlg
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published GlobalTheory.CompanionTheory.Published.Rd GlobalTheory.CompanionTheory.Published.Rd.PurityModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.Published.Rd.PurityModel.iff_two_le : GlobalTheory.CompanionTheory.Published.Rd.RegularAlgebraicPurity ↔
    ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : ℕ), 2 ≤ a → ∀ π : CuspSub L a, (CG.mk π).IsRegAlg →
      (∃ w₀ : ℤ, ∀ τ : L →+* ℂ,
        (CG.mk π).infChar ((starRingEnd ℂ).comp τ) = ((CG.mk π).infChar τ).map fun z => (w₀ : ℂ) - z) ∧
      IsCohomological π := by sorry
