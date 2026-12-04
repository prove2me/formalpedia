-- Prove2me | Theorems.hex_fe.hex_ca.Thm_GlobalTheory_Chain_IoLift_CoverKernel_adjRule_of_pair
-- name    : GlobalTheory.Chain.IoLift.CoverKernel.adjRule_of_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:26.003711+00:00
-- url     : https://prove2.me/theorems/fecaf72e-f57e-52ac-a6f2-aa2a938cfed7
-- title:
--   Cover Kernel: adj Rule of pair
-- statement:
--   The Cover Kernel construction uses the adj Rule of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoverKerOfDown.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoverKerOfDown.lean#L37-L46

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoverKerOfDown
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
open GlobalTheory.RealPar.DerivedAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.CoverKernel
variable {p q r s : ℕ}

theorem GlobalTheory.Chain.IoLift.CoverKernel.adjRule_of_pair {N : GKMod r s} {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {B : Pol p q r s →ₗ[ℂ] N.V →ₛₗ[starRingEnd ℂ] Z} (h : IsCoverPair N B) : AdjRule B := by sorry
