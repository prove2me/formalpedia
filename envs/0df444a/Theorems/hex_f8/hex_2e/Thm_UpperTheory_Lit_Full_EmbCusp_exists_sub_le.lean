-- Prove2me | Theorems.hex_f8.hex_2e.Thm_UpperTheory_Lit_Full_EmbCusp_exists_sub_le
-- name    : UpperTheory.Lit.Full.EmbCusp.exists_sub_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:43:47.540522+00:00
-- url     : https://prove2.me/theorems/f82e91d9-7ab0-52c8-802f-57ca50c4f7cb
-- title:
--   Emb Cusp: exists sub le
-- statement:
--   The Emb Cusp construction uses the exists sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/ExistsJacQuot.lean#L102-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/ExistsJacQuot.lean#L102-L118

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_c7.hex_7a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsJacQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Full UpperTheory.Lit.Full.EmbCusp

theorem UpperTheory.Lit.Full.EmbCusp.exists_sub_le {G V U W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] {A : Representation ℂ G W} {ρ₁ : Representation ℂ G U}
    {ρ : Representation ℂ G V} (ι : ρ₁.IntertwiningMap ρ) (hι : Function.Injective ι) (h : IsSubquotient A ρ₁) :
    ∃ (S : Subrepresentation ρ) (f : S.toRepresentation.IntertwiningMap A), Function.Surjective f ∧
      ∀ v ∈ S.toSubmodule, ∃ u, ι u = v := by sorry
