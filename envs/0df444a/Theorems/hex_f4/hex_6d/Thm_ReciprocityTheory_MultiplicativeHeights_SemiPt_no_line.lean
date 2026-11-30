-- Prove2me | Theorems.hex_f4.hex_6d.Thm_ReciprocityTheory_MultiplicativeHeights_SemiPt_no_line
-- name    : ReciprocityTheory.MultiplicativeHeights.SemiPt.no_line
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:14:29.614857+00:00
-- url     : https://prove2.me/theorems/f46d5f30-8f40-463d-8b63-23c819c20c3d
-- title:
--   Semi Pt: no line
-- statement:
--   The Semi Pt construction uses the no line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegZ.lean#L26-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegZ.lean#L26-L74

import Definitions.hex_0e.hex_e1.Def_ReciprocityTheory_SemistableReduction_SemiDegW
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.SemiPt
open Matrix NumberField ComplexConjugate
open scoped ComplexOrder

theorem ReciprocityTheory.MultiplicativeHeights.SemiPt.no_line {K : Type} [Field K] [NumberField K] {r : ℕ} (L : Submodule (𝓞 K) (Fin r → K))
    (hL : L.FG) (x : Fin r → K) (hx : x ≠ 0) (hline : ∀ t : K, t • x ∈ L) : False := by sorry
