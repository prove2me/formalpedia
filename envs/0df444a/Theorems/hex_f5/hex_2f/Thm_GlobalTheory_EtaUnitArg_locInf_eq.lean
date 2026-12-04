-- Prove2me | Theorems.hex_f5.hex_2f.Thm_GlobalTheory_EtaUnitArg_locInf_eq
-- name    : GlobalTheory.EtaUnitArg.locInf_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:42:04.493198+00:00
-- url     : https://prove2.me/theorems/f52fa808-be01-57cc-961c-e576ca8c3ec8
-- title:
--   Eta Unit Arg: loc Inf eq
-- statement:
--   The Eta Unit Arg construction uses the loc Inf eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaTildeIsUnitArgAtCmTypePlaces.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EtaTildeIsUnitArgAtCmTypePlaces.lean#L21-L24

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_6d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaTildeIsUnitArgAtCmTypePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.EtaUnitArg
open Classical

theorem GlobalTheory.EtaUnitArg.locInf_eq {L : Type} [Field L] [NumberField L] (w : InfinitePlace L) (z : (w.Completion)ˣ) :
    Units.map (Formalism.L2.NC.locInf w) z = infIdele L w z := by sorry
