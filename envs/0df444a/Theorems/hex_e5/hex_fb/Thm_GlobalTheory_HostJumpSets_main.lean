-- Prove2me | Theorems.hex_e5.hex_fb.Thm_GlobalTheory_HostJumpSets_main
-- name    : GlobalTheory.HostJumpSets.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:03:26.405072+00:00
-- url     : https://prove2.me/theorems/e5fbfad3-4f9b-52de-8f1a-e665f6d3e28c
-- title:
--   Host Jump Sets: main
-- statement:
--   The Host Jump Sets construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SignsAndJumpSetsAtTypePrime.lean#L151-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SignsAndJumpSetsAtTypePrime.lean#L151-L228

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_72.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfStabilizerTrivial
import Definitions.hex_1c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InducesWAndExistsEmb
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SignsAndJumpSetsAtTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.HostJumpSets
open AdmissibleParameterJ

theorem GlobalTheory.HostJumpSets.main : ∀ (D : D7) (L : SizeData₂ D) (ep : Bool), AdmissibleParameterJ.hodgeTateJumpsAtModulesForSign D ep → AdmissibleParameterJ.CloudCentreDistance L → AdmissibleParameterJ.jcCondition L → AdmissibleParameterJ.JumpAbsoluteBound L → (D.R.t : ℝ) ≤ L.sc.b → ∀ (i : D.nd.Loc) (k : Fin 2) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), D.nd.l i = D.host.g k → GoodR D.nd i r → ∃ (sg : HeightOneSpectrum (𝓞 D.host.E) → Bool) (U : HeightOneSpectrum (𝓞 D.host.E) → Finset ℤ), PairedCharacterCondition.SignOK i sg ∧ PairedCharacterCondition.HostJ i r ⌊L.etaSz⌋₊ (⌊3 * L.sc.b⌋₊ + 2) 0 sg U := by sorry
