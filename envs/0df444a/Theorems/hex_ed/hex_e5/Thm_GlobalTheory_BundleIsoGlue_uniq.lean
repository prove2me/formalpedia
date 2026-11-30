-- Prove2me | Theorems.hex_ed.hex_e5.Thm_GlobalTheory_BundleIsoGlue_uniq
-- name    : GlobalTheory.BundleIsoGlue.uniq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:58:45.815097+00:00
-- url     : https://prove2.me/theorems/ede5d71c-8a01-4540-934a-51a09abfed5d
-- title:
--   Bundle Iso Glue: uniq
-- statement:
--   The Bundle Iso Glue construction uses the uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean#L55-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BundleIsomorphismLocalToGlobal.lean#L55-L105

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BundleIsoGlue
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : E → Matrix (Fin g) (Fin g) ℂ}
  {j₁ j₂ : Fl g → Pt E g → ℂ}

theorem GlobalTheory.BundleIsoGlue.uniq {U U' : Set E} {ψ ψ' : Pt E g → ℂ}
    (h : IsBundleIso U τ (stdLat g) j₁ j₂ ψ) (h' : IsBundleIso U' τ (stdLat g) j₁ j₂ ψ')
    (hj : ∀ l ∈ stdLat g, ∀ P ∈ cov U g, j₁ l P ≠ 0)
    {b : E} (hb : b ∈ U) (hb' : b ∈ U') (hdet : IsUnit ((τ b).map Complex.im).det)
    (h0 : ψ (zeroSec g b) = 1) (h0' : ψ' (zeroSec g b) = 1) (z : Fin g → ℂ) :
    ψ (b, z) = ψ' (b, z) := by sorry
