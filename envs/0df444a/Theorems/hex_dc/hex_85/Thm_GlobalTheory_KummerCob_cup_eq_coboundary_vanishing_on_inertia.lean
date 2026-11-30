-- Prove2me | Theorems.hex_dc.hex_85.Thm_GlobalTheory_KummerCob_cup_eq_coboundary_vanishing_on_inertia
-- name    : GlobalTheory.KummerCob.cup_eq_coboundary_vanishing_on_inertia
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:07:53.518142+00:00
-- url     : https://prove2.me/theorems/dc850269-ab54-5caf-b666-3f475c83bd19
-- title:
--   Kummer Cob: cup eq coboundary vanishing on inertia
-- statement:
--   The Kummer Cob construction uses the cup eq coboundary vanishing on inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCupProductCoboundaryTheorem.lean#L16-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCupProductCoboundaryTheorem.lean#L16-L56

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_78.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerCoboundaryOfNormsStatement
import Definitions.hex_71.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainCharacterGaloisInvariantClassStatement
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TsenTheoremStatement
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjectiveStatement
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZetaMemRange
import Definitions.hex_40.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerDivisorDescendsFunctionFieldStatement
import Definitions.hex_8d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaFixesAdjoinKummerRootsAndValuesEqStatement
import Definitions.hex_31.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCupProductCoboundaryTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory GlobalTheory.KummerCob

theorem GlobalTheory.KummerCob.cup_eq_coboundary_vanishing_on_inertia : ∀ (k K Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (N : ℕ) (ζ : Ω), 0 < N → IsPrimitiveRoot ζ N →
    ∀ (a b : K) (α β : Ω), a ∈ FunctionField.ringOfIntegers k K → a⁻¹ ∈ FunctionField.ringOfIntegers k K →
      b ∈ FunctionField.ringOfIntegers k K → b⁻¹ ∈ FunctionField.ringOfIntegers k K → a ≠ 0 → b ≠ 0 →
      α ^ N = algebraMap K Ω a → β ^ N = algebraMap K Ω b →
      ∃ η : (Ω ≃ₐ[K] Ω) → ZMod N, IsLocallyConstant η ∧
        (∀ g h, kum ζ α g * kum ζ β h = η h - η (g * h) + η g) ∧
        ∀ B : ValuationSubring Ω, Over (FunctionField.ringOfIntegers k K).toSubring B → ∀ g, Inert B g → η g = 0 := by sorry
