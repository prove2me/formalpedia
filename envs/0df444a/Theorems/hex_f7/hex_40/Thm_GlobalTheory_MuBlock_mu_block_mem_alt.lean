-- Prove2me | Theorems.hex_f7.hex_40.Thm_GlobalTheory_MuBlock_mu_block_mem_alt
-- name    : GlobalTheory.MuBlock.mu_block_mem_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:48:54.527525+00:00
-- url     : https://prove2.me/theorems/f740e326-79bd-5f98-823a-3c9386418076
-- title:
--   Mu Block: mu block mem alt
-- statement:
--   The Mu Block construction uses the mu block mem alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/MuBlockMemAlt.lean#L17-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/MuBlockMemAlt.lean#L17-L52

import Definitions.hex_3a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedMuPartInBaseChange
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_31.hex_1b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SplitStepOAlt
import Definitions.hex_96.hex_9d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MuBlockMemAlt
import Theorems.hex_62.hex_c5.Thm_UpperTheory_GalN_RelA_tw
import Theorems.hex_18.hex_47.Thm_UpperTheory_GalN_RelW_tw
import Theorems.hex_78.hex_ba.Thm_UpperTheory_GalN_Spl_tw
import Theorems.hex_70.hex_74.Thm_UpperTheory_GalS_RelW_tw
import Theorems.hex_d3.hex_8a.Thm_UpperTheory_Lit_Car_RelA_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.MuBlock

theorem GlobalTheory.MuBlock.mu_block_mem_alt : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm3 D → SumRepresentations.adm5 D → _root_.Formalism.MainNotions.SumRepresentations.adm7_alt D →
    GlobalTheory.RowCopy.RowSize D → GlobalTheory.RowCopy.HeckeSplitOne D →
    ∀ (i : D.nd.Loc) (σ : D.what₂.FT) (P : D.naut.AV i) (Pa : List (Part D.naut.CG)),
    D.what₂.isot (D.nd.j i) σ ≠ ⊥ → thetaOf D.nd D.naut i σ P → IsBCV D.nd D.naut i P Pa →
    (⟨1, D.naut.tw (D.naut.muC i) D.naut.etaTinv, D.R.t⟩ : Part D.naut.CG) ∈ Pa := by sorry
