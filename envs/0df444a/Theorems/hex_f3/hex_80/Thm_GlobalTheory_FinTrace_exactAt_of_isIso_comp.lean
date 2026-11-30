-- Prove2me | Theorems.hex_f3.hex_80.Thm_GlobalTheory_FinTrace_exactAt_of_isIso_comp
-- name    : GlobalTheory.FinTrace.exactAt_of_isIso_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:00.757126+00:00
-- url     : https://prove2.me/theorems/f380b3e0-66b4-5382-9efb-c7ddfc719fde
-- title:
--   Fin Trace: exact At of is Iso comp
-- statement:
--   The Fin Trace construction uses the exact At of is Iso comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L317-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean#L317-L324

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw

theorem GlobalTheory.FinTrace.exactAt_of_isIso_comp {R : Type} [CommRing R] {C D : CochainComplex (ModuleCat.{0} R) ℕ}
    (i : C ⟶ D) (p : D ⟶ C) [IsIso (i ≫ p)] {n : ℕ} (hD : D.ExactAt n) : C.ExactAt n := by sorry
