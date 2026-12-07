-- Prove2me | Theorems.hex_e2.hex_d5.Thm_GlobalTheory_AinfK_Sep_chain_eq_zero
-- name    : GlobalTheory.AinfK.Sep.chain_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:47:25.449655+00:00
-- url     : https://prove2.me/theorems/e2d5cb51-98fb-5aa1-9022-14fb6d73de70
-- title:
--   Sep: chain eq zero
-- statement:
--   The Sep construction uses the chain eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusCompatibleThetaZero.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusCompatibleThetaZero.lean#L34-L57

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCompatibleThetaZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AinfK GlobalTheory.AinfK.Sep

theorem GlobalTheory.AinfK.Sep.chain_eq_zero {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* A) (θ : A →+* B) (p : A)
    [IsHausdorff (Ideal.span {p}) A] (hφ : φ p = p) (hp : ∀ x, x * p = 0 → x = 0)
    (hθ : ∀ y, θ p * y = 0 → y = 0)
    (hd : ∀ w : ℕ → A, (∀ n, φ (w (n + 1)) = w n) → (∀ n, θ (w n) = 0) → p ∣ w 0)
    (w : ℕ → A) (h1 : ∀ n, φ (w (n + 1)) = w n) (h2 : ∀ n, θ (w n) = 0) : w 0 = 0 := by sorry
