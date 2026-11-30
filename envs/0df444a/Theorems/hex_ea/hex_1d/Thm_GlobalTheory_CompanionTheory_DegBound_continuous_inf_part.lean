-- Prove2me | Theorems.hex_ea.hex_1d.Thm_GlobalTheory_CompanionTheory_DegBound_continuous_inf_part
-- name    : GlobalTheory.CompanionTheory.DegBound.continuous_inf_part
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:54:16.890141+00:00
-- url     : https://prove2.me/theorems/ea1dced2-a197-5c9f-821c-89a63295d2fd
-- title:
--   Deg Bound: continuous inf part
-- statement:
--   The Deg Bound construction uses the continuous inf part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L288-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L288-L294

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.DegBound.continuous_inf_part (v : InfinitePlace E) (C : Matrix (Fin n) (Fin k) (Ad E))
    (h : ∀ x : GA E n, nI (((x⁻¹ : GA E n).val * C).map (cV v)) ≠ 0) :
    Continuous fun x : GA E n => Real.log (nI (((x⁻¹ : GA E n).val * C).map (cV v))) := by sorry
