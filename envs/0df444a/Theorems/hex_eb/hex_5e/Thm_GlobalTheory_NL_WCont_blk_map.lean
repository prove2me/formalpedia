-- Prove2me | Theorems.hex_eb.hex_5e.Thm_GlobalTheory_NL_WCont_blk_map
-- name    : GlobalTheory.NL.WCont.blk_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:37:23.125463+00:00
-- url     : https://prove2.me/theorems/eb5e35b0-e01b-5268-8bd3-6aabd1e8d463
-- title:
--   WCont: blk map
-- statement:
--   The WCont construction uses the blk map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCocycleSolutionConv.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCocycleSolutionConv.lean#L28-L30

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WCont
open GlobalTheory.HWL.InvCont GlobalTheory.Cyc.Cont GlobalTheory.Cyc.InvBasis
variable {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] [DecidableEq κ]
omit [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.NL.WCont.blk_map {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (A : Matrix κ κ R) (u : κ → R) :
    (blk A u).map f = blk (A.map f) (fun i => f (u i)) := by sorry
