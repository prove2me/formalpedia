-- Prove2me | Theorems.hex_de.hex_94.Thm_GlobalTheory_TiltFaithful_near_of_tilt
-- name    : GlobalTheory.TiltFaithful.near_of_tilt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:28:49.688614+00:00
-- url     : https://prove2.me/theorems/de94dddd-ad50-58fd-999e-8dfa62599898
-- title:
--   Tilt Faithful: near of tilt
-- statement:
--   The Tilt Faithful construction uses the near of tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithful.lean#L135-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicKernelTiltInvariantsFaithful.lean#L135-L176

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjective
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
open GlobalTheory GlobalTheory.TiltFaithful
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.TiltFaithful.near_of_tilt {P : LocPrime l} (AI : LocAinf l P) (T : Finset (GQ l)) (d : GQ l) (x : OCb l)
    (y : OC l) (hy : PreTilt.coeff 0 x = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y)
    (b : Om l) (r : ℝ) (hr : (l : ℝ)⁻¹ ≤ r) (hb : ‖(b : PadicComplex l) - y‖ ≤ r)
    (hd : AI.actT d (∑ t ∈ T, AI.actT t x) = ∑ t ∈ T, AI.actT t x) :
    ‖d (∑ t ∈ T, t b) - ∑ t ∈ T, t b‖ ≤ r := by sorry
