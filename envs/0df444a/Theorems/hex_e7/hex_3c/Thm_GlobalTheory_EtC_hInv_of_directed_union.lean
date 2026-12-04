-- Prove2me | Theorems.hex_e7.hex_3c.Thm_GlobalTheory_EtC_hInv_of_directed_union
-- name    : GlobalTheory.EtC.hInv_of_directed_union
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:59:16.498908+00:00
-- url     : https://prove2.me/theorems/e73c9583-8d62-5707-8e3f-4c08c663506e
-- title:
--   Et C: h Inv of directed union
-- statement:
--   The Et C construction uses the h Inv of directed union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HInvOfDirectedUnion.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HInvOfDirectedUnion.lean#L43-L46

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfFilteredColimitStatement
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInvOfDirectedUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory.UnionHInv

theorem GlobalTheory.EtC.hInv_of_directed_union : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A] (ι : Type) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (S : ι → Subalgebra ℤ A), Monotone S → (∀ a, ∃ i, a ∈ S i) → (∀ i, IsUnit (q : S i)) → (∀ i, HInv q (S i)) → HInv q A := by sorry
