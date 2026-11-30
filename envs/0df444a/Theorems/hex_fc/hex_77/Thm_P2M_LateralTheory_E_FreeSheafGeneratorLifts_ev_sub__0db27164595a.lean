-- Prove2me | Theorems.hex_fc.hex_77.Thm_P2M_LateralTheory_E_FreeSheafGeneratorLifts_ev_sub__0db27164595a
-- name    : P2M_LateralTheory_E_FreeSheafGeneratorLifts_ev_sub__0db27164595a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:37.556962+00:00
-- url     : https://prove2.me/theorems/fc77db9b-5695-559c-bd92-b4215151823c
-- title:
--   P2 M Lateral Theory E Free Sheaf Generator Lifts ev sub  0db27164595a: P2 M Lateral Theory E Free Sheaf Generator Lifts ev sub  0db27164595a
-- statement:
--   The P2 M Lateral Theory E Free Sheaf Generator Lifts ev sub  0db27164595a construction uses the P2 M Lateral Theory E Free Sheaf Generator Lifts ev sub  0db27164595a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L148-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/WeightBoundsExistence.lean#L148-L152

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts

theorem P2M_LateralTheory_E_FreeSheafGeneratorLifts_ev_sub__0db27164595a {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (a b : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) : ev (a - b) p s h U x = ev a p s h U x - ev b p s h U x := by sorry

alias «LateralTheory».«E».«FreeSheafGeneratorLifts».«ev_sub'» := P2M_LateralTheory_E_FreeSheafGeneratorLifts_ev_sub__0db27164595a
