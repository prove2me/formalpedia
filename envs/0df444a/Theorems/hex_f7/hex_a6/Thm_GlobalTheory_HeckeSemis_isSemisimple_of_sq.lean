-- Prove2me | Theorems.hex_f7.hex_a6.Thm_GlobalTheory_HeckeSemis_isSemisimple_of_sq
-- name    : GlobalTheory.HeckeSemis.isSemisimple_of_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:15.68684+00:00
-- url     : https://prove2.me/theorems/f7a6bef7-2e79-5a15-abba-18c5a0a1f3d1
-- title:
--   Hecke Semis: is Semisimple of sq
-- statement:
--   The Hecke Semis construction uses the is Semisimple of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorsOnLocalisationSpaceSemisimple.lean#L64-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorsOnLocalisationSpaceSemisimple.lean#L64-L97

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_82.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsSemisimpleOfISupEigenspace
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorsOnLocalisationSpaceSemisimple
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
noncomputable section
open GlobalTheory GlobalTheory.HeckeSemis
open Module
variable {U : Type} [AddCommGroup U] [Module ℂ U]

theorem GlobalTheory.HeckeSemis.isSemisimple_of_sq [FiniteDimensional ℂ U] (S : Module.End ℂ U)
    (h : ∀ (μ : ℂ) (u : U), S (S u - μ • u) = μ • (S u - μ • u) → S u = μ • u) : S.IsSemisimple := by sorry
