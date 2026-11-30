-- Prove2me | Theorems.hex_f0.hex_c3.Thm_DualFramesAlt_FrameAbs_frame_exists_of_eigenvalues
-- name    : DualFramesAlt.FrameAbs.frame_exists_of_eigenvalues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:11.102223+00:00
-- url     : https://prove2.me/theorems/f0c3cafa-13aa-5271-8e62-7d80507b391e
-- title:
--   Frame Abs: frame exists of eigenvalues
-- statement:
--   The Frame Abs construction uses the frame exists of eigenvalues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L151-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FrameAbs.lean#L151-L189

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
variable {σ : A →+* A} {π : A} {ev : ℕ → A}

theorem DualFramesAlt.FrameAbs.frame_exists_of_eigenvalues {Γ : Matrix (Fin d) (Fin d) A}
    (hσ : ∀ a : A, σ a - a ∈ (Ideal.span {π} : Ideal A))
    (hΓ : MatIn (Ideal.span {π}) (Γ - 1))
    (hσπ : ∀ y : ℕ, σ (π ^ y) - (ev y + 1) * π ^ y ∈ (Ideal.span {π ^ (y + 1)} : Ideal A))
    (hσev : ∀ y : ℕ, σ (ev y) = ev y) (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : Matrix (Fin d) (Fin d) A,
      MatIn (Ideal.span {π}) (H - (∏ y ∈ Finset.Ico 1 n, ev y) • (1 : Matrix (Fin d) (Fin d) A)) ∧
      MatIn (Ideal.span {π ^ n}) (Γ * H.map σ - H) := by sorry
