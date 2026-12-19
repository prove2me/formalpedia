-- Prove2me | Theorems.hex_e9.hex_ca.Thm_UpperTheory_Kd_K4_jan
-- name    : UpperTheory.Kd.K4.jan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T19:01:38.14851+00:00
-- url     : https://prove2.me/theorems/e9ca63d7-cad4-50a9-a0bd-6d6b7f7b0820
-- title:
--   K4: jan
-- statement:
--   The K4 construction uses the jan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/BddOrder.lean#L190-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/BddOrder.lean#L190-L223

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_0b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLev
import Definitions.hex_1e.hex_44.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_BddOrder
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
open UpperTheory.Kd.K4.BoundedOrderUnits

theorem UpperTheory.Kd.K4.jan :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∃ (φ : ℂ → ℂ) (E : ℕ), X.an X.jK = (φ : Mero) ∧ DifferentiableOn ℂ φ Hs ∧ (∀ z : ℂ, ∃ τ ∈ Hs, φ τ = z) ∧
      ∀ τ ∈ Hs, analyticOrderAt (fun s => φ s - φ τ) τ ≤ E := by sorry
