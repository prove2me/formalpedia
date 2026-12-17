-- Prove2me | Theorems.hex_fc.hex_94.Thm_GlobalTheory_PolDeg_TautBaseModel_not_exists_data_of_not_symm
-- name    : GlobalTheory.PolDeg.TautBaseModel.not_exists_data_of_not_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:25:37.096016+00:00
-- url     : https://prove2.me/theorems/fc94569a-d670-5712-beeb-ff53e1ca68b3
-- title:
--   Taut Base Model: not exists data of not symm
-- statement:
--   The Taut Base Model construction uses the not exists data of not symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L158-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L158-L171

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.TautBaseModel
variable {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W)

theorem GlobalTheory.PolDeg.TautBaseModel.not_exists_data_of_not_symm [IsDomain (MvPowerSeries (Fin 1) ℚ)] :
    ∃ ε : Fin 1 → LinearMap.BilinForm ℤ (Fin 2 → ℤ), ¬ ∃ (Q : Data (MvPowerSeries (Fin 1) ℚ)) (e : Q.X ≃+ (Fin 2 → ℤ)),
      ∀ a b, ∃ k : (FractionRing (MvPowerSeries (Fin 1) ℚ))ˣ,
        (k : FractionRing (MvPowerSeries (Fin 1) ℚ)) = Taut.perFactor ℚ 1 1 1 2 ε (e a) (e b) ∧ Q.TauCoord a b k := by sorry
