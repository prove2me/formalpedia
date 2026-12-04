-- Prove2me | Theorems.hex_f8.hex_3d.Thm_GlobalTheory_GenHypOut_genHyp
-- name    : GlobalTheory.GenHypOut.genHyp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:47.467604+00:00
-- url     : https://prove2.me/theorems/f83d8bd6-8a8f-5ee8-9797-665e851f22bd
-- title:
--   Gen Hyp Out: gen Hyp
-- statement:
--   The Gen Hyp Out construction uses the gen Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeGeneratorPlacesOutsideLevelOfStable.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeGeneratorPlacesOutsideLevelOfStable.lean#L46-L52

import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceCompactOpenMembership
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Definitions.hex_58.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeGeneratorPlacesOutsideLevelOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
open GlobalTheory GlobalTheory.GenHypOut

theorem GlobalTheory.GenHypOut.genHyp : ∀ (D : D7) (cf : CharFrame D) (M : MtFam D) (C : NChoice D) (tp : TupTied D cf C),
    MtInput D M tp.tup C.Q → QOver C → GenHyp M C.Q := by sorry
