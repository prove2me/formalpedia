-- Prove2me | Theorems.hex_e7.hex_4c.Thm_UpperTheory_V_Loc_OrdinaryDeformation_rz_eq
-- name    : UpperTheory.V.Loc.OrdinaryDeformation.rz_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:22:52.673481+00:00
-- url     : https://prove2.me/theorems/e74c2d75-7abd-5d6d-acfb-29693e14fe8c
-- title:
--   Ordinary Deformation: rz eq
-- statement:
--   The Ordinary Deformation construction uses the rz eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdDual.lean#L130-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/OrdDual.lean#L130-L138

import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DualCr
import Definitions.hex_38.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DimZ1fCrystallineDeformation
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
import Definitions.hex_81.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCob
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_13.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdDual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Topology TrivSqZeroExt
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.OrdinaryDeformation

theorem UpperTheory.V.Loc.OrdinaryDeformation.rz_eq {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O)
    (E : Type) [CommRing E] [Algebra O E] :
    D.rz E = r0 D.η ((Units.map (algebraMap O E : O →* E)).comp D.Ψ) := by sorry
