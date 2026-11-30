-- Prove2me | Theorems.hex_ed.hex_3a.Thm_UpperTheory_V_UnitaryThreeInertia_surjective_of_max_le
-- name    : UpperTheory.V.UnitaryThreeInertia.surjective_of_max_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:38:21.189082+00:00
-- url     : https://prove2.me/theorems/ed3a32de-1812-5d05-91e4-094671d5fdbf
-- title:
--   Unitary Three Inertia: surjective of max le
-- statement:
--   The Unitary Three Inertia construction uses the surjective of max le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L159-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L159-L233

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
variable {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]

theorem UpperTheory.V.UnitaryThreeInertia.surjective_of_max_le [IsAdicComplete (maximalIdeal O) O] {σ : Type} [Finite σ]
    (π : MvPowerSeries σ O →ₐ[O] R) (hz : ∀ i, π (X i) ∈ maximalIdeal R)
    (h : maximalIdeal R ≤ Ideal.span (Set.range fun i => π (X i)) ⊔ (maximalIdeal O).map (algebraMap O R) ⊔
      maximalIdeal R ^ 2) : Function.Surjective π := by sorry
