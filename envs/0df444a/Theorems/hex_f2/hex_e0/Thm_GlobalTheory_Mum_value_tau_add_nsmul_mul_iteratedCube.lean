-- Prove2me | Theorems.hex_f2.hex_e0.Thm_GlobalTheory_Mum_value_tau_add_nsmul_mul_iteratedCube
-- name    : GlobalTheory.Mum.value_tau_add_nsmul_mul_iteratedCube
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:31:37.417728+00:00
-- url     : https://prove2.me/theorems/f2e0675c-e2da-5279-8637-7f0d0049fa85
-- title:
--   Mum: value tau add nsmul mul iterated Cube
-- statement:
--   The Mum construction uses the value tau add nsmul mul iterated Cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLambdaGeneratorZpowWithPeriods.lean#L37-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLambdaGeneratorZpowWithPeriods.lean#L37-L55

import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_f9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFactorNontrivial
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_58.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLambdaGeneratorZpowWithPeriods
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum
open GlobalTheory.TauTwist ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}

theorem GlobalTheory.Mum.value_tau_add_nsmul_mul_iteratedCube (hB : D.TauBimult) {z : (TK R).left} {J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι}
    (hJ : Good D.P.L z J) (a₀ m v : D.X) (k : ℕ) :
    val (D.tau (a₀ + k • m) v) (𝟙 (TK R).left) z J *
        cubN (th D z J) k (cP D (TK R) a₀) (cP D (TK R) m) (cP D (TK R) v) =
      val (D.tau a₀ v) (𝟙 (TK R).left) z J * val (D.tau m v) (𝟙 (TK R).left) z J ^ k := by sorry
