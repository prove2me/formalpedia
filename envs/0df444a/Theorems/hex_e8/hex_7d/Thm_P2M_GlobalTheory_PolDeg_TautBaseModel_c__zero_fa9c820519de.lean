-- Prove2me | Theorems.hex_e8.hex_7d.Thm_P2M_GlobalTheory_PolDeg_TautBaseModel_c__zero_fa9c820519de
-- name    : P2M_GlobalTheory_PolDeg_TautBaseModel_c__zero_fa9c820519de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:51:13.379488+00:00
-- url     : https://prove2.me/theorems/e87d5357-de33-5021-bffa-68caf7759e32
-- title:
--   P2 M Global Theory Pol Deg Taut Base Model c  zero fa9c820519de: P2 M Global Theory Pol Deg Taut Base Model c  zero fa9c820519de
-- statement:
--   The P2 M Global Theory Pol Deg Taut Base Model c  zero fa9c820519de construction uses the P2 M Global Theory Pol Deg Taut Base Model c  zero fa9c820519de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L85-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotExistsDataOfNotSymm.lean#L85-L85

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_2b.hex_a4.Thm_P2M_GlobalTheory_PolDeg_TautBase_c__zero_c30f2ad1fa8e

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

theorem P2M_GlobalTheory_PolDeg_TautBaseModel_c__zero_fa9c820519de : T.c₀ 0 = 1 := by sorry

alias «GlobalTheory».«PolDeg».«TautBaseModel».«c₀_zero» := P2M_GlobalTheory_PolDeg_TautBaseModel_c__zero_fa9c820519de
