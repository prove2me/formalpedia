-- Prove2me | Theorems.hex_eb.hex_1c.Thm_PositivityTheory_Rg_Rs_SliceClasses_C_pow_mem
-- name    : PositivityTheory.Rg.Rs.SliceClasses.C_pow_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T20:07:42.561053+00:00
-- url     : https://prove2.me/theorems/eb1c4e39-74d7-4a38-81a4-924f57f97f87
-- title:
--   Slice Classes: C pow mem
-- statement:
--   The Slice Classes construction uses the C pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceC.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceC.lean#L11-L16

import Mathlib
import Definitions.hex_08.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] {ι : Type*}

theorem PositivityTheory.Rg.Rs.SliceClasses.C_pow_mem {P : Submodule ℂ U} {f : Module.End ℂ U} (hf : ∀ v ∈ P, f v ∈ P) :
    ∀ k : ℕ, ∀ v ∈ P, (f ^ k) v ∈ P := by sorry
