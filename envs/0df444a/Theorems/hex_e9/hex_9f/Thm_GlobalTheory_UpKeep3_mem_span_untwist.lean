-- Prove2me | Theorems.hex_e9.hex_9f.Thm_GlobalTheory_UpKeep3_mem_span_untwist
-- name    : GlobalTheory.UpKeep3.mem_span_untwist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:47:19.535599+00:00
-- url     : https://prove2.me/theorems/e99f0b5b-4ee3-5962-a055-89abb4a58a21
-- title:
--   Up Keep3: mem span untwist
-- statement:
--   The Up Keep3 construction uses the mem span untwist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdjointCompositeLiftRowMemSpanGoodRationalForms.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdjointCompositeLiftRowMemSpanGoodRationalForms.lean#L48-L54

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_de.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryRep
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapOpOfKForm
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_c9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdjointCompositeLiftRowMemSpanGoodRationalForms
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.UpKeep3

theorem GlobalTheory.UpKeep3.mem_span_untwist {s : Bool} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : ι → E) (z : E)
    (h : Tw.mk s z ∈ Submodule.span ℂ (Set.range fun i => Tw.mk s (f i))) : z ∈ Submodule.span ℂ (Set.range f) := by sorry
