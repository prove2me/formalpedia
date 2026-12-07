-- Prove2me | Theorems.hex_e4.hex_14.Thm_UpperTheory_Ainf_action_tilt_fixed_of_frobenius_relation
-- name    : UpperTheory.Ainf_action_tilt_fixed_of_frobenius_relation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:02.877612+00:00
-- url     : https://prove2.me/theorems/e4147052-983f-5cd9-b56b-02d0b24e1d75
-- title:
--   Upper Theory: Ainf action tilt fixed of frobenius relation
-- statement:
--   The Upper Theory construction uses the Ainf action tilt fixed of frobenius relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/AinfActionTiltFixedOfFrobeniusRelation.lean#L42-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/AinfActionTiltFixedOfFrobeniusRelation.lean#L42-L65

import Definitions.hex_ff.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LaWDDefs
import Definitions.hex_57.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZero
import Definitions.hex_dd.hex_7c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ConclusionFinite_37c661364ca0e793
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_e6.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AinfActionTiltFixedOfFrobeniusRelation
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.WeilDeligne GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.LocLanglands GlobalTheory.Published UpperTheory.V.W

theorem UpperTheory.Ainf_action_tilt_fixed_of_frobenius_relation :
    ∀ {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (g : GQ l) (a b : ℕ), (∀ c : ↥(MaximalUnramifiedExtension l), g (((GlobalTheory.Pst.frobUr l ^ b) c : ↥(MaximalUnramifiedExtension l)) : Om l) = (((GlobalTheory.Pst.frobUr l ^ a) c : ↥(MaximalUnramifiedExtension l)) : Om l)) → ∀ (y : OCb l) (m : ℕ), 0 < m → y ^ l ^ m = y → AI.actT g (y ^ l ^ b) = y ^ l ^ a := by sorry
