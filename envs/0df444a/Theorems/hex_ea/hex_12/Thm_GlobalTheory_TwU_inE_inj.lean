-- Prove2me | Theorems.hex_ea.hex_12.Thm_GlobalTheory_TwU_inE_inj
-- name    : GlobalTheory.TwU.inE_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:34:21.814698+00:00
-- url     : https://prove2.me/theorems/ea125b7b-be33-596a-bd5e-7046dcac79ce
-- title:
--   Tw U: in E inj
-- statement:
--   The Tw U construction uses the in E inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstCoordZA.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstCoordZA.lean#L53-L56

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_a3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstCoordZA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits Classical Formalism.L2.KerInert.Loc

theorem GlobalTheory.TwU.inE_inj {p : ℕ} [Fact p.Prime] (X : Sys p) (j : ℕ) (v : X.Pl) : Function.Injective (inE X j v) := by sorry
