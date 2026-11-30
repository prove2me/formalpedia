-- Prove2me | Theorems.hex_f7.hex_5e.Thm_UpperTheory_V_UnitaryThreeInertia_wcomp_eq_of_nilp
-- name    : UpperTheory.V.UnitaryThreeInertia.wcomp_eq_of_nilp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:01.349048+00:00
-- url     : https://prove2.me/theorems/f75ea94c-12eb-5cd0-b850-eefae8c738b2
-- title:
--   Unitary Three Inertia: wcomp eq of nilp
-- statement:
--   The Unitary Three Inertia construction uses the wcomp eq of nilp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L424-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L424-L500

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O : Type} [CommRing O] {σ : Type} [Finite σ] (w : σ → ℤ)

theorem UpperTheory.V.UnitaryThreeInertia.wcomp_eq_of_nilp {A : Type} [CommRing A] [Algebra O A] (J : Ideal A) {n : ℕ} (hJ : J ^ n ≤ ⊥)
    (t : (PowerSeries A)ˣ) (ht : (t : PowerSeries A) = PowerSeries.X + 1)
    (ψ : MvPowerSeries σ O →ₐ[O] A) (φ : MvPowerSeries σ O →ₐ[O] PowerSeries A) (hψ : ∀ i, ψ (X i) ∈ J)
    (h : ∀ i, φ (X i) = ((t ^ w i : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.C (ψ (X i)))
    {j : ℤ} {G : MvPowerSeries σ O}
    (hG : φ G = ((t ^ j : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.C (ψ G)) : ψ (wcomp O w j G) = ψ G := by sorry
