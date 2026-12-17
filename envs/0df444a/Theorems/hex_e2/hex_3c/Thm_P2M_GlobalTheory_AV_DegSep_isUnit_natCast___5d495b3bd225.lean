-- Prove2me | Theorems.hex_e2.hex_3c.Thm_P2M_GlobalTheory_AV_DegSep_isUnit_natCast___5d495b3bd225
-- name    : P2M_GlobalTheory_AV_DegSep_isUnit_natCast___5d495b3bd225
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:03:01.191797+00:00
-- url     : https://prove2.me/theorems/e23c853a-d147-59d8-8332-ee1c96d555e0
-- title:
--   P2 M Global Theory AV Deg Sep is Unit nat Cast   5d495b3bd225: P2 M Global Theory AV Deg Sep is Unit nat Cast   5d495b3bd225
-- statement:
--   The P2 M Global Theory AV Deg Sep is Unit nat Cast   5d495b3bd225 construction uses the P2 M Global Theory AV Deg Sep is Unit nat Cast   5d495b3bd225 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyDegreeEqCardKernelOfKilledByInvertible.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyDegreeEqCardKernelOfKilledByInvertible.lean#L33-L36

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_24.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFlatFinrankStatement
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.DegSep

theorem P2M_GlobalTheory_AV_DegSep_isUnit_natCast___5d495b3bd225 (K : Type) [Field K] (n : ℕ) (hn : (n : K) ≠ 0) : IsUnit (n : Γ(Sp K, ⊤)) := by sorry

alias «GlobalTheory».«AV».«DegSep».«isUnit_natCast_Γ» := P2M_GlobalTheory_AV_DegSep_isUnit_natCast___5d495b3bd225
