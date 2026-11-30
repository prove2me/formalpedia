-- Prove2me | Theorems.hex_eb.hex_8a.Thm_UpperTheory_V_Alg_points_finite
-- name    : UpperTheory.V.Alg.points_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:11:26.13803+00:00
-- url     : https://prove2.me/theorems/eb8afe02-170e-5a30-ad19-b4cfc32bfe59
-- title:
--   Alg: points finite
-- statement:
--   The Alg construction uses the points finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/PointsFinite.lean#L310-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/PointsFinite.lean#L310-L383

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_a9.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Carver
import Definitions.hex_1a.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PartSpan
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_33.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_PointsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.points_finite :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (W : WPres O X R), (∀ s, W.z s ∈ maximalIdeal R) → ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra O K] [FaithfulSMul O K] [Algebra.IsAlgebraic O K] (ξ : W.A →ₐ[O] K),
      ((W.gr 0).map ξ.toLinearMap).FG →
      ∃ (t : Multiplicative X →* Kˣ) (Ξ : R →ₐ[O] K), Ξ.comp W.A.val = act W.gr t ξ ∧ Module.Finite O Ξ.range := by sorry
