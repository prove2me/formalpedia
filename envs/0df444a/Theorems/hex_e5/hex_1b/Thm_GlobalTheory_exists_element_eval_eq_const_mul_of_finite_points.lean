-- Prove2me | Theorems.hex_e5.hex_1b.Thm_GlobalTheory_exists_element_eval_eq_const_mul_of_finite_points
-- name    : GlobalTheory.exists_element_eval_eq_const_mul_of_finite_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:04.41174+00:00
-- url     : https://prove2.me/theorems/e51b7f79-ed40-5155-9e00-27179e352501
-- title:
--   Global Theory: exists element eval eq const mul of finite points
-- statement:
--   The Global Theory construction uses the exists element eval eq const mul of finite points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDenominatorFiniteAlgebra.lean#L13-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDenominatorFiniteAlgebra.lean#L13-L60

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorFiniteAlgebra
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.exists_element_eval_eq_const_mul_of_finite_points : ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (A : Type) [CommRing A] [Algebra R A] [Finite (A →ₐ[R] K)] (f : (A →ₐ[R] K) → K), ∃ (r : R) (a : A), r ≠ 0 ∧ ∀ ψ : A →ₐ[R] K, ψ a = algebraMap R K r * f ψ := by sorry
