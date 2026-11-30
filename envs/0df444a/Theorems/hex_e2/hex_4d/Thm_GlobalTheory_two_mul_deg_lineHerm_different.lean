-- Prove2me | Theorems.hex_e2.hex_4d.Thm_GlobalTheory_two_mul_deg_lineHerm_different
-- name    : GlobalTheory.two_mul_deg_lineHerm_different
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:11:10.382988+00:00
-- url     : https://prove2.me/theorems/e24da748-29b9-4390-8d00-8904840e1bf6
-- title:
--   Global Theory: two mul deg line Herm different
-- statement:
--   The Global Theory construction uses the two mul deg line Herm different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/OneMulConjFracOneEqInvDifferent.lean#L154-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/OneMulConjFracOneEqInvDifferent.lean#L154-L172

import Mathlib
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
variable {K E M L : Type} [Field K] [NumberField K] [Field E] [NumberField E] [IsCMField E] [Algebra K E]
  [Field M] [NumberField M] [Field L] [NumberField L]

theorem GlobalTheory.two_mul_deg_lineHerm_different {𝔄 : FractionalIdeal (𝓞 E)⁰ E}
    (h𝔄 : 𝔄 * conjFrac 𝔄 = (differentIdeal (𝓞 K) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)⁻¹)
    (n : (M →+* ℂ) → ℝ) (hn : ∀ s, 0 < n s) (j : M →+* L) (τ : E →+* L) :
    2 * deg (lineHerm (fun s => n (s.comp j)) fun _ => hn _)
        (Submodule.span (𝓞 L) (τ '' (𝔄 * differentIdeal (𝓞 K) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))) =
      -meanLog M n + Real.log (rootDiscr K) - Real.log (rootDiscr E) := by sorry
