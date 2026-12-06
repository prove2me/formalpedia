-- Prove2me | Theorems.hex_fa.hex_93.Thm_GlobalTheory_NL_CmpCris_wachLattice_comparison_dcris
-- name    : GlobalTheory.NL.CmpCris.wachLattice_comparison_dcris
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:23:43.281785+00:00
-- url     : https://prove2.me/theorems/fa932c53-5b16-598e-b215-8c5635556db9
-- title:
--   Cmp Cris: wach Lattice comparison dcris
-- statement:
--   The Cmp Cris construction uses the wach Lattice comparison dcris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeComparisonDcris.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeComparisonDcris.lean#L12-L18

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmpIsoOfExpansions
import Definitions.hex_52.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeComparisonDcris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CmpCris

theorem GlobalTheory.NL.CmpCris.wachLattice_comparison_dcris (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) : P3 D HW F Cm := by sorry
