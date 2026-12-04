-- Prove2me | Theorems.hex_eb.hex_d1.Thm_GlobalTheory_HeckeLocAct_actEx_of
-- name    : GlobalTheory.HeckeLocAct.actEx_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:18:07.281958+00:00
-- url     : https://prove2.me/theorems/ebd10b4b-6ddd-5a77-904a-7f176c47d81c
-- title:
--   Hecke Loc Act: act Ex of
-- statement:
--   The Hecke Loc Act construction uses the act Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeRingActsFaithfullyOnLocalisedLattice.lean#L273-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeRingActsFaithfullyOnLocalisedLattice.lean#L273-L309

import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_0c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsFaithfullyOnLocalisedLattice
import Theorems.hex_38.hex_b6.Thm_Formalism_L2_Fam_NPC_partCompl_of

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
noncomputable section
open GlobalTheory GlobalTheory.HeckeLocAct
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {B : LocBase0 H what₂}

theorem GlobalTheory.HeckeLocAct.actEx_of : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂) (hs : HeckeStd0 B) (hd : FinDimV B),
    MtLoc B (partCompl_of hs hd) → HeckeIntTw B → SemisimpleTw B → ActEx B (partCompl_of hs hd) := by sorry
