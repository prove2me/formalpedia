-- Prove2me | Theorems.hex_e6.hex_c9.Thm_GlobalTheory_Dict_ThetaHalf_span_smul
-- name    : GlobalTheory.Dict.ThetaHalf.span_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:32:15.934173+00:00
-- url     : https://prove2.me/theorems/e6c99eca-8d3a-58fc-a4b7-ad5930139685
-- title:
--   Theta Half: span smul
-- statement:
--   The Theta Half construction uses the span smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelOneThetaNeZeroOnIdealHalfLattice.lean#L84-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelOneThetaNeZeroOnIdealHalfLattice.lean#L84-L100

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionNeZeroAtDivisionPointSelfDualStatement
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelOneThetaNeZeroOnIdealHalfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict
open GlobalTheory.SW hiding Level
open scoped ComplexConjugate Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ThetaHalf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.Dict.ThetaHalf.span_smul (X : Data E r) {L : Lt E r} (hL : SelfD X L) {𝔪 : Ideal (𝓞 E)} {M : ℕ}
    (hM : M ≠ 0) (h𝔪 : 𝔪 * conjI 𝔪 = Ideal.span {(M : 𝓞 E)}) :
    Submodule.span E ((𝔪 • L : Lt E r) : Set (Fin r → E)) = ⊤ := by sorry
