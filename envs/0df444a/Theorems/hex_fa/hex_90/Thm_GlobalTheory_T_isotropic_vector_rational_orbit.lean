-- Prove2me | Theorems.hex_fa.hex_90.Thm_GlobalTheory_T_isotropic_vector_rational_orbit
-- name    : GlobalTheory.T.isotropic_vector_rational_orbit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:06:53.892924+00:00
-- url     : https://prove2.me/theorems/fa90ba47-f216-5172-b02d-7f3b8fdaf604
-- title:
--   T: isotropic vector rational orbit
-- statement:
--   The T construction uses the isotropic vector rational orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbitStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbitStatement.lean#L12-L13

import Mathlib
import Definitions.hex_84.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbit
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_24.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isotropic_vector_rational_orbit : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (j₀ j₁ r s : ℕ), B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B X X₁ j₀ j₁ → ∀ x : Fin n → E, x ≠ 0 → form σ X.J x x = 0 → ∃ γ ∈ ratU σ X.J, mat γ *ᵥ incV F x = incV F H.x := by sorry
