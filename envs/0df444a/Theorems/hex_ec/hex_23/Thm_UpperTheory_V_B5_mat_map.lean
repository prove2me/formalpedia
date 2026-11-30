-- Prove2me | Theorems.hex_ec.hex_23.Thm_UpperTheory_V_B5_mat_map
-- name    : UpperTheory.V.B5.mat_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:15:53.28649+00:00
-- url     : https://prove2.me/theorems/ec238715-8806-4633-8753-5a10aee76e2d
-- title:
--   B5: mat map
-- statement:
--   The B5 construction uses the mat map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/MemZpowersIff.lean#L81-L84

import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.B5
open UpperTheory.V.Bern UpperTheory.V.B4
variable (A : Type) [CommRing A] {Γ : Type} [CommGroup Γ]
variable {A}

theorem UpperTheory.V.B5.mat_map {B : Type} [CommRing B] (f : A →+* B) (c : Γ) (ε : ℤ) (z : MonoidAlgebra A Γ) :
    mat c ε (MonoidAlgebra.mapRingHom Γ f z) = (mat c ε z).map f := by sorry
