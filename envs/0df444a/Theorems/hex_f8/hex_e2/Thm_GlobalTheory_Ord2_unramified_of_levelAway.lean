-- Prove2me | Theorems.hex_f8.hex_e2.Thm_GlobalTheory_Ord2_unramified_of_levelAway
-- name    : GlobalTheory.Ord2.unramified_of_levelAway
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:36:17.068838+00:00
-- url     : https://prove2.me/theorems/f8e2ea64-35e2-5581-8c12-e9d3f2f587c4
-- title:
--   Ord2: unramified of level Away
-- statement:
--   The Ord2 construction uses the unramified of level Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnramifiedOfLevelAwayInertiaCharacters.lean#L9-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnramifiedOfLevelAwayInertiaCharacters.lean#L9-L46

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondIffRhoOfGoodPoint
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedOfLevelAwayInertiaCharacters
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.unramified_of_levelAway : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (W : R2 Ω l) (M : ℕ), 1 ≤ M → LevelAway l M W → ∃ S : Finset Pl, ContainsAbove S l ∧ ∀ w, w ∉ S → ∀ B : ValuationSubring Ω, IsPlaceOver B w → Ine (F := ℚ) B ≤ W.ker := by sorry
