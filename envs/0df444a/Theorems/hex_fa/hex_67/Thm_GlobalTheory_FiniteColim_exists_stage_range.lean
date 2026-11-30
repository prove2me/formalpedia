-- Prove2me | Theorems.hex_fa.hex_67.Thm_GlobalTheory_FiniteColim_exists_stage_range
-- name    : GlobalTheory.FiniteColim.exists_stage_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:06.948125+00:00
-- url     : https://prove2.me/theorems/fa67287e-dc65-551e-9eb8-2540bcc15ba0
-- title:
--   Finite Colim: exists stage range
-- statement:
--   The Finite Colim construction uses the exists stage range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L96-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyFiniteBaseChangeFilteredColimit.lean#L96-L111

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]

theorem GlobalTheory.FiniteColim.exists_stage_range {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommRingCat.{0}}
    {c : Cocone F} (hc : IsColimit c) (j : J) (s : Finset c.pt) :
    ∃ (k : J) (_ : j ⟶ k), ∀ x ∈ s, x ∈ Set.range (c.ι.app k).hom := by sorry
