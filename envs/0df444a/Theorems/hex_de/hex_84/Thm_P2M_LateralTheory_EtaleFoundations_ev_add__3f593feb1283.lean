-- Prove2me | Theorems.hex_de.hex_84.Thm_P2M_LateralTheory_EtaleFoundations_ev_add__3f593feb1283
-- name    : P2M_LateralTheory_EtaleFoundations_ev_add__3f593feb1283
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:25:47.212591+00:00
-- url     : https://prove2.me/theorems/de844c15-fad0-5cbc-9e65-cea545d25767
-- title:
--   P2 M Lateral Theory Etale Foundations ev add  3f593feb1283: P2 M Lateral Theory Etale Foundations ev add  3f593feb1283
-- statement:
--   The P2 M Lateral Theory Etale Foundations ev add  3f593feb1283 construction uses the P2 M Lateral Theory Etale Foundations ev add  3f593feb1283 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsForPairing.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleAlexanderWhitneyCupCochainExistsForPairing.lean#L31-L36

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a0.hex_5b.Def_Development_EtaleCohomology_TateTwists_EtaleCupCompatibleWithCoefficientMapsOfSpec
import Definitions.hex_98.hex_63.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupCochainExistsForPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_ev_add__3f593feb1283 {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n)
    (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (α + β) p s h U x = ev α p s h U x + ev β p s h U x := by sorry

alias «LateralTheory».«EtaleFoundations».«ev_add'» := P2M_LateralTheory_EtaleFoundations_ev_add__3f593feb1283
