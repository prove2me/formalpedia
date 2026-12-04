-- Prove2me | Theorems.hex_ef.hex_41.Thm_GlobalTheory_T_heckeRing_acts_on_lattice_as_operators
-- name    : GlobalTheory.T.heckeRing_acts_on_lattice_as_operators
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:05:55.952589+00:00
-- url     : https://prove2.me/theorems/ef41adae-f411-590f-889a-3fb2b5c9835b
-- title:
--   T: hecke Ring acts on lattice as operators
-- statement:
--   The T construction uses the hecke Ring acts on lattice as operators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeRingActsOnLatticeAsOperatorsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeRingActsOnLatticeAsOperatorsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ef.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsOnLatticeAsOperators
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d1.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsOnLatticeAsOperatorsStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeRing_acts_on_lattice_as_operators : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂) (hs : HeckeStd0 B) (hd : FinDimV B) (hL : MtLoc B (partCompl_of hs hd)) (hAct : ActEx B (partCompl_of hs hd)), ActHK B hs hd hL hAct := by sorry
