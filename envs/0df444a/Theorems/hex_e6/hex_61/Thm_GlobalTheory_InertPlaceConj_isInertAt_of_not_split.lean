-- Prove2me | Theorems.hex_e6.hex_61.Thm_GlobalTheory_InertPlaceConj_isInertAt_of_not_split
-- name    : GlobalTheory.InertPlaceConj.isInertAt_of_not_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:36:28.343483+00:00
-- url     : https://prove2.me/theorems/e661579e-a32b-53fa-959b-6d35b62cd813
-- title:
--   Inert Place Conj: is Inert At of not split
-- statement:
--   The Inert Place Conj construction uses the is Inert At of not split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnramifiedNonsplitExistsConjInvolutionUniformise.lean#L14-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnramifiedNonsplitExistsConjInvolutionUniformise.lean#L14-L60

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_ad.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplexConjIsometryInertCompletion
import Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedNonsplitExistsConjInvolutionUniformise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.InertPlaceConj
open GlobalTheory.SelfDualGenus
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.InertPlaceConj.isInertAt_of_not_split (w : HeightOneSpectrum (𝓞 E))
    (hu : Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) (hs : ¬ IsSplitAt w) :
    Formalism.UG.IsInertAt (maximalRealSubfield E) E (w.under (𝓞 (maximalRealSubfield E))) w := by sorry
