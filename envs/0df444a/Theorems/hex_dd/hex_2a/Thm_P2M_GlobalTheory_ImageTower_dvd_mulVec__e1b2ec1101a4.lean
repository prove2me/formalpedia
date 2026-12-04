-- Prove2me | Theorems.hex_dd.hex_2a.Thm_P2M_GlobalTheory_ImageTower_dvd_mulVec__e1b2ec1101a4
-- name    : P2M_GlobalTheory_ImageTower_dvd_mulVec__e1b2ec1101a4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:28:04.617885+00:00
-- url     : https://prove2.me/theorems/dd2abf75-4c27-5082-92d2-bc7172c7b887
-- title:
--   P2 M Global Theory Image Tower dvd mul Vec  e1b2ec1101a4: P2 M Global Theory Image Tower dvd mul Vec  e1b2ec1101a4
-- statement:
--   The P2 M Global Theory Image Tower dvd mul Vec  e1b2ec1101a4 construction uses the P2 M Global Theory Image Tower dvd mul Vec  e1b2ec1101a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MittagLefflerImageBreuilKisinModPow.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MittagLefflerImageBreuilKisinModPow.lean#L47-L50

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_a3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteBreuilKisinQuotientPrimePowXPowStatement
import Definitions.hex_24.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MittagLefflerImageBreuilKisinModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.ImageTower
variable {S A : Type} [CommRing S] [CommRing A] (e : S →+* A) (p : ℕ) {d : ℕ} {d' : ℕ → ℕ}
  (R : ∀ n, Matrix (Fin d) (Fin (d' n)) A)
variable {e p R}

theorem P2M_GlobalTheory_ImageTower_dvd_mulVec__e1b2ec1101a4 {κ ι : Type} [Fintype ι] {q : A} (D : Matrix κ ι A) (h : ∀ i j, q ∣ D i j)
    (v : ι → A) (i : κ) : q ∣ (D *ᵥ v) i := by sorry

alias «GlobalTheory».«ImageTower».«dvd_mulVec'» := P2M_GlobalTheory_ImageTower_dvd_mulVec__e1b2ec1101a4
