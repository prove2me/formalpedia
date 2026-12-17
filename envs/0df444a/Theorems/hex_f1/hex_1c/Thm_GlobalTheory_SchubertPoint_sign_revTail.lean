-- Prove2me | Theorems.hex_f1.hex_1c.Thm_GlobalTheory_SchubertPoint_sign_revTail
-- name    : GlobalTheory.SchubertPoint.sign_revTail
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:43:08.530779+00:00
-- url     : https://prove2.me/theorems/f11c957d-5c02-559d-9fe9-f21c6ce67cc6
-- title:
--   Schubert Point: sign rev Tail
-- statement:
--   The Schubert Point construction uses the sign rev Tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagMapChernRootsPointPoly.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagMapChernRootsPointPoly.lean#L51-L54

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_14.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagMapChernRootsPointPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.SchubertPoint

theorem GlobalTheory.SchubertPoint.sign_revTail (p q : ℕ) :
    ((Equiv.Perm.sign (revTail p q) : ℤ) : ℝ) = (-1) ^ (∑ j : Fin q, (j : ℕ)) := by sorry
