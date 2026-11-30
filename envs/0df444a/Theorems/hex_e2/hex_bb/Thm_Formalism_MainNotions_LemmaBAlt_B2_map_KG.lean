-- Prove2me | Theorems.hex_e2.hex_bb.Thm_Formalism_MainNotions_LemmaBAlt_B2_map_KG
-- name    : Formalism.MainNotions.LemmaBAlt.B2.map_KG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:54:44.208671+00:00
-- url     : https://prove2.me/theorems/e2bbc081-81f2-52cb-9d65-b05eb2eb9a53
-- title:
--   B2: map KG
-- statement:
--   The B2 construction uses the map KG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L768-L778
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L768-L778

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
variable (R : Type*) [CommRing R] {N : ℕ}
variable {R}

theorem Formalism.MainNotions.LemmaBAlt.B2.map_KG {n : ℕ} {P Q : Type*} [CommRing P] [CommRing Q] (φ : P →+* Q) (c : ℤ) (hs : ℕ → ℕ)
    (x : ℕ → Fin n → P) : ∀ j J, φ (KG c hs x j J) = KG c hs (fun j m => φ (x j m)) j J
  := by sorry
