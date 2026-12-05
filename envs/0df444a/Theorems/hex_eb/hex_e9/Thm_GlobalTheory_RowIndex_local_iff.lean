-- Prove2me | Theorems.hex_eb.hex_e9.Thm_GlobalTheory_RowIndex_local_iff
-- name    : GlobalTheory.RowIndex.local_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:03:15.321135+00:00
-- url     : https://prove2.me/theorems/ebe935b6-b6fe-5fa2-ae0a-1cf91d158a0c
-- title:
--   Row Index: local iff
-- statement:
--   The Row Index construction uses the local iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolRatioRows.lean#L286-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolRatioRows.lean#L286-L404

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_6d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedDegreeOneOfNcardPlacesOver
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_35.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioProd
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG MeasureTheory
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}

theorem GlobalTheory.RowIndex.local_iff {N p k s : ℕ} (hN : N = s + k + 1 + s) {R L : Type} [CommRing R] [AddCommGroup L] [Module R L]
    {r r' : R →+* ZMod p} (c : L →ₛₗ[r] (Fin N → ZMod p)) (c' : L →ₛₗ[r'] (Fin N → ZMod p)) (b b' : Fin N → L)
    (hb : ∀ j, c (b j) = Pi.single j 1) (hb' : ∀ j, c' (b' j) = Pi.single j 1)
    (h1 : ∀ j : Fin N, j.1 < s → b j = b' j.rev) (h2 : ∀ j : Fin N, j.1 = s + k → b j = - b' j)
    (ε : R) (hε : r' ε = 0) (h3 : ∀ j : Fin N, s ≤ j.1 → j.1 < s + k → ε • b j = b j)
    (T : L →ₗ[R] L) (M : GL (Fin N) (ZMod p))
    (hM : ∀ i j, c (T (b j)) i = M.1 i j ∧ c' (T (b' j)) i = (M⁻¹).1 j i) :
    ((∀ j : Fin N, j.1 < s + k →
        c (T (b j) - b j) ∈ Submodule.span (ZMod p) (c '' (b '' {i | i < j})) ∧
        c' (T (b j) - b j) ∈ Submodule.span (ZMod p) (c' '' (b '' {i | i < j}))) ∧
      ∀ j : Fin N, j.1 = s + k →
        c (T (b j) - b j) ∈ Submodule.span (ZMod p) (c '' (b '' {i | i.1 < s})) ∧
        c' (T (b j) - b j) ∈ Submodule.span (ZMod p) (c' '' (b '' {i | i.1 < s}))) ↔
      Formalism.MainNotions.StandardLattice.IsRowLev k s M.1 := by sorry
