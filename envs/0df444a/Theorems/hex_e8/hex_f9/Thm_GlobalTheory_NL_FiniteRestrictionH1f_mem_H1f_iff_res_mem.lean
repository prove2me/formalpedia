-- Prove2me | Theorems.hex_e8.hex_f9.Thm_GlobalTheory_NL_FiniteRestrictionH1f_mem_H1f_iff_res_mem
-- name    : GlobalTheory.NL.FiniteRestrictionH1f.mem_H1f_iff_res_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:20:48.569849+00:00
-- url     : https://prove2.me/theorems/e8f98445-e4dd-46c9-be4e-15b9477b0872
-- title:
--   Finite Restriction H1f: mem H1f iff res mem
-- statement:
--   The Finite Restriction H1f construction uses the mem H1f iff res mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemH1fIffResMem.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemH1fIffResMem.lean#L10-L19

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryOfFiniteIndex
import Definitions.hex_3d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemH1fIffResMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FiniteRestrictionH1f

theorem GlobalTheory.NL.FiniteRestrictionH1f.mem_H1f_iff_res_mem : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW),
    Pr2b D HW F := by sorry
