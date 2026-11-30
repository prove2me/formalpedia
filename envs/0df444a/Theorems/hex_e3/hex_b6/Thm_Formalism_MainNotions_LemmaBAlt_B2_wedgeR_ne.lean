-- Prove2me | Theorems.hex_e3.hex_b6.Thm_Formalism_MainNotions_LemmaBAlt_B2_wedgeR_ne
-- name    : Formalism.MainNotions.LemmaBAlt.B2.wedgeR_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:50:04.105827+00:00
-- url     : https://prove2.me/theorems/e3b691d3-5166-5bc5-a60d-97bfc719e98b
-- title:
--   B2: wedge R ne
-- statement:
--   The B2 construction uses the wedge R ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L201-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L201-L205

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
variable {n : ℕ} {P : Type*} [CommRing P] {c : ℤ} {hs : ℕ → ℕ} {x : ℕ → Fin n → P} {j : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.wedgeR_ne {y : Fin n → P} {Kv : Finset (Fin n) → P} {J : Finset (Fin n)} (h : wedgeR y Kv J ≠ 0) :
    ∃ m ∈ J, Kv (J.erase m) ≠ 0 := by sorry
