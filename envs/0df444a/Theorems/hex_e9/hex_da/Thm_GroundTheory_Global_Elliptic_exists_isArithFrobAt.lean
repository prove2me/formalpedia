-- Prove2me | Theorems.hex_e9.hex_da.Thm_GroundTheory_Global_Elliptic_exists_isArithFrobAt
-- name    : GroundTheory.Global.Elliptic.exists_isArithFrobAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:03.174477+00:00
-- url     : https://prove2.me/theorems/e9dab5c4-ff5f-5bf7-9c65-ac07bb330dae
-- title:
--   Elliptic: exists is Arith Frob At
-- statement:
--   The Elliptic construction uses the exists is Arith Frob At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L169-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L169-L206

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem GroundTheory.Global.Elliptic.exists_isArithFrobAt (L : IntermediateField K ℂ) [FiniteDimensional K L] [IsGalois K L]
    (τ : L ≃ₐ[K] L) {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧ v ∈ degreeOnePrimes ℚ K ∧
      ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal ∧
        w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ IsArithFrobAt (𝓞 K) τ w.asIdeal := by sorry
