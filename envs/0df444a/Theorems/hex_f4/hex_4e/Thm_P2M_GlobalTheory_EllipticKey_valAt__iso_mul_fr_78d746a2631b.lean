-- Prove2me | Theorems.hex_f4.hex_4e.Thm_P2M_GlobalTheory_EllipticKey_valAt__iso_mul_fr_78d746a2631b
-- name    : P2M_GlobalTheory_EllipticKey_valAt__iso_mul_fr_78d746a2631b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:31:19.294136+00:00
-- url     : https://prove2.me/theorems/f44ed0b2-69e0-5766-9ef1-b6a847e74cc9
-- title:
--   P2 M Global Theory Elliptic Key val At  iso mul fr 78d746a2631b: P2 M Global Theory Elliptic Key val At  iso mul fr 78d746a2631b
-- statement:
--   The P2 M Global Theory Elliptic Key val At  iso mul fr 78d746a2631b construction uses the P2 M Global Theory Elliptic Key val At  iso mul fr 78d746a2631b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsEllipticKeyDataValueEqDiscriminant.lean#L141-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsEllipticKeyDataValueEqDiscriminant.lean#L141-L159

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInIsoElliptic
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_69.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConstOfSqMulTendstoZero
import Definitions.hex_55.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPeriodPairOfLatticeInLine
import Definitions.hex_b4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsWeierstrassCoordinatesOnLine
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEllipticKeyDataValueEqDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.EllipticKey
open Filter Topology GlobalTheory.WeierstrassCurve

theorem P2M_GlobalTheory_EllipticKey_valAt__iso_mul_fr_78d746a2631b {A : Over (Sp ℂ)} [GrpObj A] {L N : LB A.left} {g : ℕ} (u : HolUnif A L g)
    (w : LB.Iso L N) {rig : LB.Gen (L.pull (eSec A))} {r : LB.Gen (N.pull (eSec A))} (hr : ∀ j, r.s j = 1)
    (hu : u.IsRig rig) (hw : LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec A) (fun _ => 1)) rig r)
    (j : N.ι) (i : L.ι) (h : ⊤ ≤ eSec A ⁻¹ᵁ (N.U j ⊓ L.U i)) :
    valAt' (eSec A) (N.U j ⊓ L.U i) (w.s (j, i)).val * u.fr i 0 = 1 := by sorry

alias «GlobalTheory».«EllipticKey».«valAt'_iso_mul_fr» := P2M_GlobalTheory_EllipticKey_valAt__iso_mul_fr_78d746a2631b
