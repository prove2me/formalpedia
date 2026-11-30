-- Prove2me | Theorems.hex_f2.hex_87.Thm_DualFramesAlt_FrameAbs_frame_products
-- name    : DualFramesAlt.FrameAbs.frame_products
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:16:11.822643+00:00
-- url     : https://prove2.me/theorems/f287f866-29bc-53c7-be1d-f3816032dbdf
-- title:
--   Frame Abs: frame products
-- statement:
--   The Frame Abs construction uses the frame products property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L340-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L340-L349

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}

theorem DualFramesAlt.FrameAbs.frame_products {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A}
    {Γ : Matrix (Fin d) (Fin d) A} {π : A} {ev : ℕ → A} (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M)
    (H F : Matrix (Fin d) (Fin d) A)
    (hH : IsFrame σ Γ π (∏ y ∈ Finset.Ico 1 M, ev y) M H)
    (hF : IsDualFrame σ Γ π (∏ y ∈ Finset.Ico 1 M, ev y) M F)
    (hc : ∀ a : A, (∏ y ∈ Finset.Ico 1 M, ev y) * a ∈ (Ideal.span {π ^ M} : Ideal A) →
      a ∈ (Ideal.span {π ^ M} : Ideal A)) :
    MatIn (Ideal.span {π ^ M}) (F * H - (∏ y ∈ Finset.Ico 1 M, ev y) ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) ∧
    MatIn (Ideal.span {π ^ M}) (H * F - (∏ y ∈ Finset.Ico 1 M, ev y) ^ 2 • (1 : Matrix (Fin d) (Fin d) A)) := by sorry
