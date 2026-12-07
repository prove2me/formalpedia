-- Prove2me | Theorems.hex_f6.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_TypeSpace_span_orbit_stable__d3ae7ac15a83
-- name    : P2M_GlobalTheory_CompanionTheory_TypeSpace_span_orbit_stable__d3ae7ac15a83
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:53.668515+00:00
-- url     : https://prove2.me/theorems/f680cc87-adc9-54e8-a23f-aa783c4e8145
-- title:
--   P2 M Global Theory Companion Theory Type Space span orbit stable  d3ae7ac15a83: P2 M Global Theory Companion Theory Type Space span orbit stable  d3ae7ac15a83
-- statement:
--   The P2 M Global Theory Companion Theory Type Space span orbit stable  d3ae7ac15a83 construction uses the P2 M Global Theory Companion Theory Type Space span orbit stable  d3ae7ac15a83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteIrreducibleFixedVectors.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteIrreducibleFixedVectors.lean#L25-L36

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_9b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteIrreducibleFixedVectors
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.SmoothRep
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TypeSpace
variable {K X : Type*} [Group K] [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem P2M_GlobalTheory_CompanionTheory_TypeSpace_span_orbit_stable__d3ae7ac15a83 (π : K →* (X →L[ℂ] X)) (F : X) (g : K) :
    ∀ v ∈ Submodule.span ℂ (Set.range fun k : K => π k F),
      π g v ∈ Submodule.span ℂ (Set.range fun k : K => π k F) := by sorry

alias «GlobalTheory».«CompanionTheory».«TypeSpace».«span_orbit_stable'» := P2M_GlobalTheory_CompanionTheory_TypeSpace_span_orbit_stable__d3ae7ac15a83
