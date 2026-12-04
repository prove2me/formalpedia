-- Prove2me | Theorems.hex_ff.hex_c0.Thm_GlobalTheory_PairingLawZeroCounterexample_isotropic_at_sq
-- name    : GlobalTheory.PairingLawZeroCounterexample.isotropic_at_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:44.485622+00:00
-- url     : https://prove2.me/theorems/ffc09ad2-6cf5-5bfc-9463-4470b0a9c802
-- title:
--   Pairing Law Zero Counterexample: isotropic at sq
-- statement:
--   The Pairing Law Zero Counterexample construction uses the isotropic at sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/ExistsTwoTorsionWeilDegenerate.lean#L165-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AbelianLawCounterexamples/ExistsTwoTorsionWeilDegenerate.lean#L165-L176

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsOfCubeBundleGenerator
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsTwoTorsionWeilDegenerate
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PairingLawZeroCounterexample
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw

theorem GlobalTheory.PairingLawZeroCounterexample.isotropic_at_sq {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) (m : ℕ) {T : Over S}
    (hm : IsUnit ((m * m : ℕ) : Γ(T.left, ⊤))) {x y : T ⟶ P.A} (hx : x ^ m = 1) (hy : y ^ m = 1) :
    WeilIs P.A P.L (m * m) x y 1 := by sorry
