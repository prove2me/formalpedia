-- Prove2me | Theorems.hex_e2.hex_96.Thm_PositivityTheory_Rg_BcB_F_Eig_HeckeFixedSubspaceSpan_avg_left
-- name    : PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.avg_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:01:16.554122+00:00
-- url     : https://prove2.me/theorems/e296c8fa-1d55-5ac3-bd3c-e96ae3055011
-- title:
--   Hecke Fixed Subspace Span: avg left
-- statement:
--   The Hecke Fixed Subspace Span construction uses the avg left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InertEigenvalues/HeckeSumP.lean#L40-L49

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_8a.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_HeckeSumP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig
open PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.avg_left (ρ : Representation ℂ H V) (S : Subgroup H) [Fintype (H ⧸ S)] (z : V)
    (hz : ∀ h ∈ S, ρ h z = z) (j : H) :
    ρ j (∑ r : H ⧸ S, ρ r.out z) = ∑ r : H ⧸ S, ρ r.out z := by sorry
