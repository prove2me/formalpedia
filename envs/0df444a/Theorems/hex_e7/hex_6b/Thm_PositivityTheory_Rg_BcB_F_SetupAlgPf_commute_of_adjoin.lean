-- Prove2me | Theorems.hex_e7.hex_6b.Thm_PositivityTheory_Rg_BcB_F_SetupAlgPf_commute_of_adjoin
-- name    : PositivityTheory.Rg.BcB.F.SetupAlgPf.commute_of_adjoin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:30:13.392084+00:00
-- url     : https://prove2.me/theorems/e76b0d12-5945-598c-a960-3040a4112ecd
-- title:
--   Setup Alg Pf: commute of adjoin
-- statement:
--   The Setup Alg Pf construction uses the commute of adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/SetupAlgPf.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/SetupAlgPf.lean#L63-L80

import Definitions.hex_c9.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupExOf
import Definitions.hex_52.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupAlgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.SetupAlgPf
variable {ι : Type} {H : ι → Type} [∀ s, NormedAddCommGroup (H s)] [∀ s, InnerProductSpace ℂ (H s)]
  [∀ s, CompleteSpace (H s)] {d : ℕ}

theorem PositivityTheory.Rg.BcB.F.SetupAlgPf.commute_of_adjoin {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Ring B]
    [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (f : A →⋆ₐ[ℂ] B) (b : B) (t : Set A)
    (h : ∀ x ∈ t, Commute b (f x) ∧ Commute b (star (f x))) :
    ∀ x ∈ StarAlgebra.adjoin ℂ t, Commute b (f x) := by sorry
