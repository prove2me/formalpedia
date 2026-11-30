-- Prove2me | Theorems.hex_ec.hex_81.Thm_GlobalTheory_ScalInt_isScal_of_normalises
-- name    : GlobalTheory.ScalInt.isScal_of_normalises
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:45:20.401917+00:00
-- url     : https://prove2.me/theorems/ec81e762-12b2-568c-9849-033d638c24e1
-- title:
--   Scal Int: is Scal of normalises
-- statement:
--   The Scal Int construction uses the is Scal of normalises property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L73-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L73-L324

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTopStatement
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
import Definitions.hex_ca.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.ScalInt

theorem GlobalTheory.ScalInt.isScal_of_normalises (K : Type) [Field K] (O : ValuationSubring K) (k : Type) [Field k] (r : O →+* k)
    (hr : Function.Surjective r) (n ρ κ : ℕ) (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (a : Fin n → Fin n → k) (ha : ∀ i j, symEdge ρ κ i j → a i j ≠ 0) (m : GL (Fin n) K)
    (H1 : ∀ x : GL (Fin n) O, bc r x ∈ unipSym k n ρ κ → ∃ x' : GL (Fin n) O,
      bc O.subtype x' = m * bc O.subtype x * m⁻¹ ∧ ψ (edgeVal ρ κ a (bc r x')) = ψ (edgeVal ρ κ a (bc r x)))
    (H2 : ∀ x : GL (Fin n) O, bc r x ∈ unipSym k n ρ κ → ∃ x' : GL (Fin n) O,
      bc O.subtype x' = m⁻¹ * bc O.subtype x * m) : IsScal O m := by sorry
