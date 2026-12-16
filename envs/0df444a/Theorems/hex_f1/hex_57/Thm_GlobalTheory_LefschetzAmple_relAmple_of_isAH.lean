-- Prove2me | Theorems.hex_f1.hex_57.Thm_GlobalTheory_LefschetzAmple_relAmple_of_isAH
-- name    : GlobalTheory.LefschetzAmple.relAmple_of_isAH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:08:20.934161+00:00
-- url     : https://prove2.me/theorems/f15756f6-130f-5417-b25d-a198856ccdfd
-- title:
--   Lefschetz Ample: rel Ample of is AH
-- statement:
--   The Lefschetz Ample construction uses the rel Ample of is AH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleOfAppellHumbert.lean#L27-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleOfAppellHumbert.lean#L27-L71

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalTorusAlgebraic
import Definitions.hex_38.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HermFormSwapOfIsHermitian
import Definitions.hex_57.hex_33.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleFramesIff
import Definitions.hex_b0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularOverlatticeRiemannFormStatement
import Definitions.hex_5b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShiftSemicharactersNestedLatticesStatement
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfAppellHumbertThetaFunctionStatement
import Definitions.hex_2e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFourthPowerUnderIsogenyStatement
import Definitions.hex_08.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineHomOfLiftTranslationFiniteIndexLatticesStatement
import Definitions.hex_3f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfAppellHumbert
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LefschetzAmple

theorem GlobalTheory.LefschetzAmple.relAmple_of_isAH : ∀ (g : ℕ) (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A →
    ∀ (M : LB A.left) (u : HolUnif A M g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ),
    M.IsLB → u.IsAH Hm χ → Out.RelAmple A M := by sorry
