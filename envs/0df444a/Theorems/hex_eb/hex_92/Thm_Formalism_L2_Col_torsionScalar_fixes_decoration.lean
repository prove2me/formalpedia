-- Prove2me | Theorems.hex_eb.hex_92.Thm_Formalism_L2_Col_torsionScalar_fixes_decoration
-- name    : Formalism.L2.Col.torsionScalar_fixes_decoration
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:49:18.087369+00:00
-- url     : https://prove2.me/theorems/eb9222b0-b12a-56a5-afdc-f18660de39aa
-- title:
--   Col: torsion Scalar fixes decoration
-- statement:
--   The Col construction uses the torsion Scalar fixes decoration property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L581-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L581-L612

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.torsionScalar_fixes_decoration (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) {n : ℕ}
    {SG : Finset (HeightOneSpectrum (𝓞 E))} (ζ : NumberField.Units.torsion E) (d : DecoSet E n ∅ SG) :
    ((v0sc hconj n ζ, v0kG n SG ∅ 0 ζ) : UF E n × GLG E n SG) • d = d := by sorry
