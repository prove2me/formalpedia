-- Prove2me | Theorems.hex_ec.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_KG_congr
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.KG_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:54:09.962928+00:00
-- url     : https://prove2.me/theorems/ecbba6b9-5cd0-5f2b-b3e6-149fa0378cef
-- title:
--   Col: KG congr
-- statement:
--   The Col construction uses the KG congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L104-L110

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {n : ℕ} {P : Type} [CommRing P]

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.KG_congr (c : ℤ) {hs hs' : ℕ → ℕ} {x x' : ℕ → Fin n → P} :
    ∀ t, (∀ j, j ≤ t → hs j = hs' j) → (∀ j, j < t → x j = x' j) → KG c hs x t = KG c hs' x' t
  := by sorry
