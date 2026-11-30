-- Prove2me | Theorems.hex_eb.hex_f8.Thm_GlobalTheory_Eis_Conv_Discr_finite_and_eventually_eq_zero
-- name    : GlobalTheory.Eis.Conv.Discr.finite_and_eventually_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:15:29.913232+00:00
-- url     : https://prove2.me/theorems/ebf8f177-4f81-55dc-a63e-0f5e3df6e551
-- title:
--   Discr: finite and eventually eq zero
-- statement:
--   The Discr construction uses the finite and eventually eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactAdelesRationalPointsFiniteEventuallyZero.lean#L78-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompactAdelesRationalPointsFiniteEventuallyZero.lean#L78-L104

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactAdelesRationalPointsFiniteEventuallyZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.Eis.Conv
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv GlobalTheory.Eis.Conv.Discr
open Filter Topology

theorem GlobalTheory.Eis.Conv.Discr.finite_and_eventually_eq_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (Ω : Set (AF F ⊗[F] E)), IsCompact Ω → {x : E | inclR (F := F) (AF F) x ∈ Ω}.Finite ∧ ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ ω ∈ Ω, ∀ x : E, inclR (F := F) (AF F) x = (halfE F E).1 ^ m * ω → x = 0 := by sorry
