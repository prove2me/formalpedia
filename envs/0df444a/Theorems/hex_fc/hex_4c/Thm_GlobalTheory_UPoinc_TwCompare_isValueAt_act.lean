-- Prove2me | Theorems.hex_fc.hex_4c.Thm_GlobalTheory_UPoinc_TwCompare_isValueAt_act
-- name    : GlobalTheory.UPoinc.TwCompare.isValueAt_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:13:01.792678+00:00
-- url     : https://prove2.me/theorems/fc4c9286-bff5-5e21-a662-a0af477c9772
-- title:
--   Tw Compare: is Value At act
-- statement:
--   The Tw Compare construction uses the is Value At act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueEqRootMulThetaOperatorValue.lean#L179-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueEqRootMulThetaOperatorValue.lean#L179-L191

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermute
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueEqRootMulThetaOperatorValue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.TwCompare
open GlobalTheory.ThetaPtMove GlobalTheory.CommPairing GlobalTheory.ConstFam

theorem GlobalTheory.UPoinc.TwCompare.isValueAt_act {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} (ρ : S.Real) (t h : S.Gam) {σ}
    (H : IsActOf ρ.P.A ρ.P.L S.N (ρ.U t) (ρ.s ρ.i₀) σ) :
    IsValueAt ρ.P.A ρ.P.L S.N σ (ρ.pt h) (powFrame ρ.P.A ρ.P.L (ρ.pt h) (ρ.fr h) S.N)
      (fn (∑ l, algebraMap o S.R (S.ρ t l ρ.i₀) * ⟨S.ev h l, S.ev_mem h l⟩ : S.R)) := by sorry
