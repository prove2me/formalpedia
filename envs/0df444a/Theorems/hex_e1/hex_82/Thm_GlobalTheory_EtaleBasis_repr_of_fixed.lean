-- Prove2me | Theorems.hex_e1.hex_82.Thm_GlobalTheory_EtaleBasis_repr_of_fixed
-- name    : GlobalTheory.EtaleBasis.repr_of_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:50:50.285463+00:00
-- url     : https://prove2.me/theorems/e1829254-e61d-5387-a0b9-ccdf963bfe41
-- title:
--   Etale Basis: repr of fixed
-- statement:
--   The Etale Basis construction uses the repr of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRangeMap.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRangeMap.lean#L15-L21

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_d3.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLatticStatement
import Definitions.hex_d8.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtalePhiMatrixDecompletionToWachStatement
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRangeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.EtaleBasis
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

theorem GlobalTheory.EtaleBasis.repr_of_fixed (e : Module.Basis (Fin r) R M) (τ : R →+* R) (A : M →+ M)
    (hA : ∀ c x, A (c • x) = τ c • A x) (he : ∀ i, A (e i) = e i) (x : M) (i : Fin r) :
    e.repr (A x) i = τ (e.repr x i) := by sorry
