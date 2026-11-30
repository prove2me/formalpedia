-- Prove2me | Theorems.hex_ee.hex_73.Thm_GlobalTheory_PolyCycloValue_nval_mul_pow
-- name    : GlobalTheory.PolyCycloValue.nval_mul_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:45:52.300883+00:00
-- url     : https://prove2.me/theorems/ee73c3ef-f31d-5972-ace8-de5b691fe4ad
-- title:
--   Poly Cyclo Value: nval mul pow
-- statement:
--   The Poly Cyclo Value construction uses the nval mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationPolynomialAtRootOfUnitySubOne.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationPolynomialAtRootOfUnitySubOne.lean#L95-L106

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_fd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOneStatement
import Definitions.hex_5f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationAlgebraMapEqStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationPolynomialAtRootOfUnitySubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.PolyCycloValue
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem GlobalTheory.PolyCycloValue.nval_mul_pow (l : ℕ) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) (n : ℕ) :
    Formalism.MainNotions.BlochKatoReduction.Gen.nval R l (x * y ^ n) =
      Formalism.MainNotions.BlochKatoReduction.Gen.nval R l x + n * Formalism.MainNotions.BlochKatoReduction.Gen.nval R l y := by sorry
