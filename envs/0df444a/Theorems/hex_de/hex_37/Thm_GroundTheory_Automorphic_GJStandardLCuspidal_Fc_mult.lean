-- Prove2me | Theorems.hex_de.hex_37.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_Fc_mult
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.Fc_mult
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:29:50.529105+00:00
-- url     : https://prove2.me/theorems/de37333a-9e14-5ecd-9aab-d3a344f65f28
-- title:
--   GJStandard LCuspidal: Fc mult
-- statement:
--   The GJStandard LCuspidal construction uses the Fc mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L490-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L490-L530

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
  (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJStandardLCuspidal.Fc_mult (ha : a ≠ 0) (hx0 : ∀ v, x v ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (y : GL (Fin n) (v.adicCompletion K)) (g' : AdelicGL K n) (hcomm : ∀ z, g' * Ev v z = Ev v z * g') :
    Fc P D a x hx μ (g' * Ev v y) * Fc P D a x hx μ 1 =
      Fc P D a x hx μ g' * Fc P D a x hx μ (Ev v y) := by sorry
