-- Prove2me | Theorems.hex_ff.hex_8d.Thm_GlobalTheory_AdmLoc_CycWitness_exists_premises_block
-- name    : GlobalTheory.AdmLoc.CycWitness.exists_premises_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:57:45.067345+00:00
-- url     : https://prove2.me/theorems/ff8dd619-3458-57a5-a5c3-1dd773c26c1c
-- title:
--   Cyc Witness: exists premises block
-- statement:
--   The Cyc Witness construction uses the exists premises block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L301-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L301-L311

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc GlobalTheory.AdmLoc.CycWitness
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.AdmLoc.CycWitness.exists_premises_block (hl : 17 ≤ l) (P : LocPrime l) (AI : LocAinf l P)
    (hT : Nonempty (LocTied l P AI)) (t : ℕ) (h1 : 1 ≤ t) (h4 : t ≤ 4) :
    ∃ (K LL : FinExt l) (emb : ZMod 1 → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)) (D : TopData 1 1)
      (Γ : GalData ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)),
      D.t = t ∧ Standing P K LL emb Γ.lam ∧ IsTopGal (P.PD K) emb D Γ ∧ D.T1 l ∧ D.T2 l ∧ D.T3 l := by sorry
