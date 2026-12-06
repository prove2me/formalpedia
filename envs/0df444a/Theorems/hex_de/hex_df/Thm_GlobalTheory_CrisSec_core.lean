-- Prove2me | Theorems.hex_de.hex_df.Thm_GlobalTheory_CrisSec_core
-- name    : GlobalTheory.CrisSec.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T20:49:07.821929+00:00
-- url     : https://prove2.me/theorems/dedf5551-b789-5b61-aad7-71c197a29640
-- title:
--   Cris Sec: core
-- statement:
--   The Cris Sec construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusSectionAcrisBreuilKisin.lean#L185-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusSectionAcrisBreuilKisin.lean#L185-L296

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusProperties
import Definitions.hex_50.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDvdTiltUniformizerPowAcrisEventually
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusSectionAcrisBreuilKisin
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
open GlobalTheory GlobalTheory.CrisSec
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.CrisSec.core (l q N : ℕ) (hl : ∀ x : R, (l : R) * x = 0 → x = 0) (hc : IsAdicComplete (Ideal.span {(l : R)}) R)
    (φ : R →+* R) (u : R) (hu : φ u = u ^ q) (hq : 0 < q) (α α' β β' Γ : Matrix (Fin d) (Fin d) R)
    (hα : α * α' = ((l : R) ^ (2 * N)) • 1) (hβ : β * β' = ((l : R) ^ (2 * N)) • 1)
    (hΓ : (l : R) • (α - β) = u ^ q • Γ) (n₀ : ℕ)
    (hn₀ : ∀ n, n₀ ≤ n → (l : R) ^ ((2 * N + 1) * (n + 1) + 1) ∣ u ^ (q ^ (n + 1) - 1)) :
    ∃ (k : ℕ) (Q Q' : Matrix (Fin d) (Fin d) R), Q * Q' = (l : R) ^ (2 * k) • 1 ∧
      (∃ Y, Q - (l : R) ^ k • 1 = u • Y) ∧ (∃ Y, Q' - (l : R) ^ k • 1 = u • Y) ∧ Q * β = α * Q.map φ := by sorry
