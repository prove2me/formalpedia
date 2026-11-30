-- Prove2me | Theorems.hex_ff.hex_f0.Thm_GlobalTheory_T_hermitian_quadratic_form_orbit_rational_vector_eq
-- name    : GlobalTheory.T.hermitian_quadratic_form_orbit_rational_vector_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:31:16.546508+00:00
-- url     : https://prove2.me/theorems/fff0c549-2cc1-5696-b623-13a667f10c36
-- title:
--   T: hermitian quadratic form orbit rational vector eq
-- statement:
--   The T construction uses the hermitian quadratic form orbit rational vector eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianQuadraticFormOrbitRationalVectorEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianQuadraticFormOrbitRationalVectorEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticFormOrbitRationalVectorEq
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_3d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticFormOrbitRationalVectorEqStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_quadratic_form_orbit_rational_vector_eq : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (R : Type) [CommRing R] [Algebra F R] (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (x : Fin 1 → Fin M → E) (a : F), hE σ J (x 0) (x 0) = algebraMap F E a → ∀ g : HA R σ J, qR R σ J ((g • ratTup (F := F) R x) 0) = algebraMap F R a := by sorry
