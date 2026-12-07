-- Prove2me | Theorems.hex_ef.hex_dd.Thm_GlobalTheory_TriBasis_led_tri
-- name    : GlobalTheory.TriBasis.led_tri
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:43.736288+00:00
-- url     : https://prove2.me/theorems/efdd58e0-3ff2-5683-ba56-b678b9510081
-- title:
--   Tri Basis: led tri
-- statement:
--   The Tri Basis construction uses the led tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TriangularSystemMonomialProductsBasis.lean#L79-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TriangularSystemMonomialProductsBasis.lean#L79-L137

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TriangularSystemMonomialProductsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.TriBasis
variable {σ : Type} {R : Type} [CommRing R]

theorem GlobalTheory.TriBasis.led_tri {l : ℕ} (hl : 2 ≤ l) (i : ℕ) (v : Rˣ) {a b : MvPolynomial ℕ R}
    (ha : a ∈ MvPolynomial.supported R (Set.Iio i))
    (hb : b ∈ MvPolynomial.supported R (Set.Iio i)) :
    Led revLex (MvPolynomial.C (v : R) * MvPolynomial.X i ^ l + a * MvPolynomial.X i + b)
      (Finsupp.single i l) := by sorry
