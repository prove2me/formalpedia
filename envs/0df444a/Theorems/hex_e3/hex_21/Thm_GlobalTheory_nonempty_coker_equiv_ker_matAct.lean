-- Prove2me | Theorems.hex_e3.hex_21.Thm_GlobalTheory_nonempty_coker_equiv_ker_matAct
-- name    : GlobalTheory.nonempty_coker_equiv_ker_matAct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:38:36.079382+00:00
-- url     : https://prove2.me/theorems/e321eedf-7777-5034-aac6-cc52724e7fe8
-- title:
--   Global Theory: nonempty coker equiv ker mat Act
-- statement:
--   The Global Theory construction uses the nonempty coker equiv ker mat Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthKerMatActKmodEqAddValDet.lean#L39-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthKerMatActKmodEqAddValDet.lean#L39-L108

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthKerMatActKmodEqAddValDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Formalism.MainNotions.BlochKatoReduction Formalism.BasicNotions

theorem GlobalTheory.nonempty_coker_equiv_ker_matAct {O : Type} [CommRing O] [IsDomain O] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) O) (h : A.det ≠ 0) :
    Nonempty (((Fin n → O) ⧸ LinearMap.range A.mulVecLin) ≃ₗ[O]
      LinearMap.ker (matAct (M := KmodO O) A)) := by sorry
