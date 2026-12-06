-- Prove2me | Theorems.hex_e3.hex_e7.Thm_GlobalTheory_OrdLoc_CriticalPoints_reduce
-- name    : GlobalTheory.OrdLoc.CriticalPoints.reduce
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:03:36.343226+00:00
-- url     : https://prove2.me/theorems/e3e799cd-1a12-548c-a5e8-b1ea66e63a52
-- title:
--   Critical Points: reduce
-- statement:
--   The Critical Points construction uses the reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/CrystallinePointsSaturatedOrdinaryIdealArtinian.lean#L35-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/CrystallinePointsSaturatedOrdinaryIdealArtinian.lean#L35-L110

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_66.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallineDeformationPointsSaturatedOrdinaryIdeStatement
import Definitions.hex_ef.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnramifiedLiftDeformation
import Definitions.hex_ba.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnivEx
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_ae.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OrdinaryDeformation
import Definitions.hex_f1.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallinePointsSaturatedOrdinaryIdealArtinian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
noncomputable section
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.CriticalPoints
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ)

theorem GlobalTheory.OrdLoc.CriticalPoints.reduce (hP : LocalPublishedTheorems)
    (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E]
    [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E]
    (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B]
    [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower O E B]
    [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) (f : U.R →ₐ[O] B)
    (hD : D.InDcr (π : B →+* E) (push f U.r.hom))
    (E₀ : Type) [Field E₀] [Algebra ℚ_[l] E₀] [Module.Finite ℚ_[l] E₀] [Algebra O E₀] [Algebra ℤ_[l] E₀]
    [IsScalarTower ℤ_[l] O E₀] [IsScalarTower ℤ_[l] ℚ_[l] E₀] [IsFractionRing O E₀]
    [Algebra E₀ E] [IsScalarTower O E₀ E] [Algebra E₀ B] [IsScalarTower E₀ E B]
    [IsScalarTower O E₀ B] [IsScalarTower ℚ_[l] E₀ B] [IsScalarTower ℤ_[l] E₀ B] :
    IY D U ≤ RingHom.ker f := by sorry
