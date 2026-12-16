-- Prove2me | Theorems.hex_fb.hex_8b.Thm_GlobalTheory_T_jacquetRallis_linear_orbitalIntegral_descent
-- name    : GlobalTheory.T.jacquetRallis_linear_orbitalIntegral_descent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:26:06.919164+00:00
-- url     : https://prove2.me/theorems/fb8b302f-84e9-5885-96a1-817779c44933
-- title:
--   T: jacquet Rallis linear orbital Integral descent
-- statement:
--   The T construction uses the jacquet Rallis linear orbital Integral descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisLinearOrbitalIntegralDescentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisLinearOrbitalIntegralDescentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_dd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisLinearOrbitalIntegralDescent
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_27.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisLinearOrbitalIntegralDescentStatement
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquetRallis_linear_orbitalIntegral_descent : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E] [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (ψ : AddChar F ℂ), IsStdChar ψ → ∀ (m : A.Meas ψ) (r : ℕ) (M : Meas r F E) (τ : A.K) (p : Fin r → F) (lam : F), A.IsGen τ p → ∀ f' : Gl r F → ℂ, IsTest f' → ∃ (φ' : A.K × A.K → ℂ) (κ : ℂ), IsTest φ' ∧ ∀ a : A.K, IsUnit a → orbG M f' (sec (A.invK τ p lam a)) = κ * A.orbK m.μK φ' a ∧ orbG M (fourG M ψ f') (sec (A.invK τ p lam a)) = κ * A.orbK m.μK (A.fourK m.μK ψ φ') a := by sorry
