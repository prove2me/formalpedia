-- Prove2me | Theorems.hex_f3.hex_2a.Thm_GlobalTheory_CompanionTheory_CommAlg_ker_eq_span_single_sub_one
-- name    : GlobalTheory.CompanionTheory.CommAlg.ker_eq_span_single_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:51:07.366605+00:00
-- url     : https://prove2.me/theorems/f32aab68-15b2-4dec-aa8a-583870900474
-- title:
--   Comm Alg: ker eq span single sub one
-- statement:
--   The Comm Alg construction uses the ker eq span single sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CompactCentralizerTranslate.lean#L10-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CompactCentralizerTranslate.lean#L10-L110

import Mathlib
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg
open AddMonoidAlgebra

theorem GlobalTheory.CompanionTheory.CommAlg.ker_eq_span_single_sub_one :
    ∀ (k X A : Type) [Field k] [AddCommGroup X] [CommRing A] [Nontrivial A] [Bialgebra k A]
      (φ : AddMonoidAlgebra k X →ₐc[k] A), Function.Surjective φ →
      ∃ Y : AddSubgroup X, RingHom.ker (φ : AddMonoidAlgebra k X →+* A) =
        Ideal.span {f | ∃ y ∈ Y, f = AddMonoidAlgebra.single y (1 : k) - 1} := by sorry
