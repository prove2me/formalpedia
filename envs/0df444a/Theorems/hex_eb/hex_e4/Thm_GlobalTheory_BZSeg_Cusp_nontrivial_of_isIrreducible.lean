-- Prove2me | Theorems.hex_eb.hex_e4.Thm_GlobalTheory_BZSeg_Cusp_nontrivial_of_isIrreducible
-- name    : GlobalTheory.BZSeg.Cusp.nontrivial_of_isIrreducible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:21.640283+00:00
-- url     : https://prove2.me/theorems/ebe49c74-e629-5a7e-b9a7-ef8ae005cfe9
-- title:
--   Cusp: nontrivial of is Irreducible
-- statement:
--   The Cusp construction uses the nontrivial of is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/CuspidalGenericity/Bridge.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/CuspidalGenericity/Bridge.lean#L12-L16

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9b.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_CuspidalGenericity_Direct
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_bc.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_CuspidalGenericity_Bridge
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open GlobalTheory GlobalTheory.BZSeg GlobalTheory.BZSeg.Cusp

theorem GlobalTheory.BZSeg.Cusp.nontrivial_of_isIrreducible {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (h : ρ.IsIrreducible) : Nontrivial V := by sorry
