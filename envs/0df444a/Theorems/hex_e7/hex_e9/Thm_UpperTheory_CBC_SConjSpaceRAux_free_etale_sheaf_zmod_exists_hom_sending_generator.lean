-- Prove2me | Theorems.hex_e7.hex_e9.Thm_UpperTheory_CBC_SConjSpaceRAux_free_etale_sheaf_zmod_exists_hom_sending_generator
-- name    : UpperTheory.CBC.SConjSpaceRAux.free_etale_sheaf_zmod_exists_hom_sending_generator
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:28:16.878621+00:00
-- url     : https://prove2.me/theorems/e7e9d170-aacc-517f-99ca-caad4e1be144
-- title:
--   SConj Space RAux: free etale sheaf zmod exists hom sending generator
-- statement:
--   The SConj Space RAux construction uses the free etale sheaf zmod exists hom sending generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceR.lean#L160-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceR.lean#L160-L174

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_38.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceR
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Topology Matrix
open scoped ContDiff RestrictedProduct
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SConjSpaceRAux
open UpperTheory.V.TR
open GlobalTheory.CuspRep (Ad Af GA pFin sFin finGL ratGL cornerGL map_cornerGL_of_zero IsCuspidal ratN unip BlockIx pFin_finGL)
open GlobalTheory.BarPull (map_map_comm continuous_mapGL map_unip)
variable {M : Type} [Field M] [NumberField M] [IsTotallyReal M]
variable {σ : M ≃+* M} {s : Ad M ≃+* Ad M}

theorem UpperTheory.CBC.SConjSpaceRAux.free_etale_sheaf_zmod_exists_hom_sending_generator (hs : IsGalAd σ s) :
    ∃ t : Rinf M →+* Rinf M, Function.Surjective t ∧ ∀ x, pInf M (s x) = t (pInf M x) := by sorry
