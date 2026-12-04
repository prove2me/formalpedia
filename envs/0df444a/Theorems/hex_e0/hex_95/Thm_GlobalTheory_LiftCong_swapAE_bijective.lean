-- Prove2me | Theorems.hex_e0.hex_95.Thm_GlobalTheory_LiftCong_swapAE_bijective
-- name    : GlobalTheory.LiftCong.swapAE_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:47:15.014587+00:00
-- url     : https://prove2.me/theorems/e0950cc4-a232-54f5-8ba7-d2052a66643f
-- title:
--   Lift Cong: swap AE bijective
-- statement:
--   The Lift Cong construction uses the swap AE bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelLiftFiniteCongruence.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelLiftFiniteCongruence.lean#L83-L84

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_71.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftCong

theorem GlobalTheory.LiftCong.swapAE_bijective (D : D7) : Function.Bijective (swapAE D) := by sorry
