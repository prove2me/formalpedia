-- Prove2me | Theorems.hex_f3.hex_01.Thm_GlobalTheory_TauFrame_exists_sub_basis
-- name    : GlobalTheory.TauFrame.exists_sub_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:56:43.768794+00:00
-- url     : https://prove2.me/theorems/f30110fa-d530-5d2b-9794-82996dc1bf30
-- title:
--   Tau Frame: exists sub basis
-- statement:
--   The Tau Frame construction uses the exists sub basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubBasis.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSubBasis.lean#L14-L23

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ba.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.TauFrame

theorem GlobalTheory.TauFrame.exists_sub_basis {C : Type} [Field C] {d r : ℕ} (f : Fin d → Fin r → C)
    (hf : Submodule.span C (Set.range f) = ⊤) :
    ∃ κ : Fin r → Fin d, LinearIndependent C (fun k => f (κ k)) := by sorry
