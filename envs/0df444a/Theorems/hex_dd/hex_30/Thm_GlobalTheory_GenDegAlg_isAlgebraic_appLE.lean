-- Prove2me | Theorems.hex_dd.hex_30.Thm_GlobalTheory_GenDegAlg_isAlgebraic_appLE
-- name    : GlobalTheory.GenDegAlg.isAlgebraic_appLE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:17:10.371821+00:00
-- url     : https://prove2.me/theorems/dd307e87-7179-5a0b-92fe-4be972187a22
-- title:
--   Gen Deg Alg: is Algebraic app LE
-- statement:
--   The Gen Deg Alg construction uses the is Algebraic app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicAppLE.lean#L10-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicAppLE.lean#L10-L48

import Mathlib
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicAppLE
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.GenDegAlg

theorem GlobalTheory.GenDegAlg.isAlgebraic_appLE : ∀ {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X), π (genericPoint Y) = genericPoint X → π.residueDegree (genericPoint Y) ≠ 0 → ∀ {U : X.Opens} {V : Y.Opens}, IsAffineOpen U → (V : Set Y).Nonempty → ∀ h : V ≤ π ⁻¹ᵁ U, (letI := (π.appLE U V h).hom.toAlgebra; Algebra.IsAlgebraic Γ(X, U) Γ(Y, V)) := by sorry
