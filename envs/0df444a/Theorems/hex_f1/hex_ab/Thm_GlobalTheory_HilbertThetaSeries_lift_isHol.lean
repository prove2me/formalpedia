-- Prove2me | Theorems.hex_f1.hex_ab.Thm_GlobalTheory_HilbertThetaSeries_lift_isHol
-- name    : GlobalTheory.HilbertThetaSeries.lift_isHol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T17:25:34.258985+00:00
-- url     : https://prove2.me/theorems/f1ab55d5-40d1-550f-94a2-ac291121cedb
-- title:
--   Hilbert Theta Series: lift is Hol
-- statement:
--   The Hilbert Theta Series construction uses the lift is Hol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsIsHolAdelicLiftOfEvenWeightSystem.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsIsHolAdelicLiftOfEvenWeightSystem.lean#L15-L45

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_62.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_MaximalCompactGL2FiniteAdeleCharacterization
import Definitions.hex_ff.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsAdelicLiftOfHilbertSystem
import Definitions.hex_0e.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_AdelicLiftMemSmoothKilledByLowering
import Definitions.hex_6d.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_AdelicLiftKFiniteOfIsLift
import Definitions.hex_58.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_AdelicLiftHasModerateGrowth
import Definitions.hex_3e.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_InfGLScalar
import Definitions.hex_36.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsIsHolAdelicLiftOfEvenWeightSystem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries

theorem GlobalTheory.HilbertThetaSeries.lift_isHol : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ), Even k →
    ∀ (Ψ : GL (Fin 2) (Af F) → Hn F → ℂ), Sys k Ψ → ∃ φ : TR.Sm F 2, IsLift k Ψ φ.1 ∧ IsHol k (fun _ => 0) 1 φ := by sorry
