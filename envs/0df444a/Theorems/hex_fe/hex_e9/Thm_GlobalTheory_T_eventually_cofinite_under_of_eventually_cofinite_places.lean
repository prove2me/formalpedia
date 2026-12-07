-- Prove2me | Theorems.hex_fe.hex_e9.Thm_GlobalTheory_T_eventually_cofinite_under_of_eventually_cofinite_places
-- name    : GlobalTheory.T.eventually_cofinite_under_of_eventually_cofinite_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:02:13.063345+00:00
-- url     : https://prove2.me/theorems/fee9cd63-844f-57b2-8357-c4da74d1907b
-- title:
--   T: eventually cofinite under of eventually cofinite places
-- statement:
--   The T construction uses the eventually cofinite under of eventually cofinite places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EventuallyCofiniteUnderOfEventuallyCofinitePlaceStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EventuallyCofiniteUnderOfEventuallyCofinitePlaceStatement.lean#L11-L12

import Mathlib
import Definitions.hex_1f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyCofiniteUnderOfEventuallyCofinitePlace
import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyCofiniteUnderOfEventuallyCofinitePlaceStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eventually_cofinite_under_of_eventually_cofinite_places : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] (P : HeightOneSpectrum (𝓞 K) → Prop), (∀ᶠ v in Filter.cofinite, P v) → ∀ᶠ w : HeightOneSpectrum (𝓞 M) in Filter.cofinite, P (w.under (𝓞 K)) := by sorry
