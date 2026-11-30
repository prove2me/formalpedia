-- Prove2me | Theorems.hex_ee.hex_8d.Thm_Formalism_MainNotions_LemmaBAlt_B2_wedge_tan
-- name    : Formalism.MainNotions.LemmaBAlt.B2.wedge_tan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:50:04.156912+00:00
-- url     : https://prove2.me/theorems/ee8d8593-4456-5a9c-876b-1a1f19c1c688
-- title:
--   B2: wedge tan
-- statement:
--   The B2 construction uses the wedge tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L260-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L260-L274

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.wedge_tan {o cost : ℕ} {Kj : Finset (Fin (r + K)) → MvPolynomial σ R} {pl : Finset (Fin r) → MvPolynomial σ R}
    {tn : Finset (Fin K) → MvPolynomial σ R} {y : Fin (r + K) → MvPolynomial σ R}
    (hD : ∀ J, weightedHomogeneousComponent wv o (Kj J) = pl (Jp J) * tn (Jt J))
    (hyt : ∀ b, IsW wv (y (Fin.natAdd r b)) cost)
    (hoff : ∀ J, ∀ a ∈ Jp J, ∀ e,
      Ord wv (cost + o + 1) ((-1) ^ e * y (Fin.castAdd K a) * Kj (J.erase (Fin.castAdd K a))))
    (J : Finset (Fin (r + K))) :
    weightedHomogeneousComponent wv (cost + o) (wedgeR y Kj J) =
      pl (Jp J) * wedgeR (fun b => y (Fin.natAdd r b)) tn (Jt J) := by sorry
