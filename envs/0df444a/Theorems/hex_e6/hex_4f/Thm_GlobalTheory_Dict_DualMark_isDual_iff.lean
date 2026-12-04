-- Prove2me | Theorems.hex_e6.hex_4f.Thm_GlobalTheory_Dict_DualMark_isDual_iff
-- name    : GlobalTheory.Dict.DualMark.isDual_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:52:44.252953+00:00
-- url     : https://prove2.me/theorems/e64fe979-2c45-5b3c-ad2e-38d3cfa12fa6
-- title:
--   Dual Mark: is Dual iff
-- statement:
--   The Dual Mark construction uses the is Dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DualHalfLevelMarkingExistsAndMatch.lean#L233-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DualHalfLevelMarkingExistsAndMatch.lean#L233-L247

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DualMark
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}

theorem GlobalTheory.Dict.DualMark.isDual_iff {B : LinearMap.BilinForm ℤ L} (hB : ∀ x y : L, EF X x y = B x y) (k : ℕ)
    (mk δ : Dw.La →ₗ[𝓞 E] L) :
    IsDual X l (cexp (2 * Real.pi * I * (k / l.M))) L (L.subtype ∘ₗ mk) (L.subtype ∘ₗ δ) ↔
      ∀ x, ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), (l.M : ℤ) ∣ (k : ℤ) * Dw.EF x a + B (δ x) (mk a) := by sorry
