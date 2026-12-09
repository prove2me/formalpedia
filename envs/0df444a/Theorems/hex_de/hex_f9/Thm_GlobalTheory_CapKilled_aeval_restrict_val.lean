-- Prove2me | Theorems.hex_de.hex_f9.Thm_GlobalTheory_CapKilled_aeval_restrict_val
-- name    : GlobalTheory.CapKilled.aeval_restrict_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:20:05.998898+00:00
-- url     : https://prove2.me/theorems/def90a7c-34a9-5dc4-8b77-23a7f0c3430d
-- title:
--   Cap Killed: aeval restrict val
-- statement:
--   The Cap Killed construction uses the aeval restrict val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameKilledCapelliSpaceFiniteDimensionalOfFiniten.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameKilledCapelliSpaceFiniteDimensionalOfFiniten.lean#L15-L25

import Mathlib
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Definitions.hex_46.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfCommutingFiniteAlgebraJointEi
import Definitions.hex_e7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenforms
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureFinite
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_c9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKilledCapelliSpaceFiniteDimensionalOfFiniten
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.AutGrowth
noncomputable section
open GlobalTheory GlobalTheory.CapKilled
open Polynomial

theorem GlobalTheory.CapKilled.aeval_restrict_val {M : Type} [AddCommGroup M] [Module ℂ M] (f : Module.End ℂ M) (p : Submodule ℂ M)
    (h : ∀ x ∈ p, f x ∈ p) (P : ℂ[X]) (v : p) :
    ((aeval (f.restrict h) P) v : M) = aeval f P (v : M) := by sorry
