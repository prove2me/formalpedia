-- Prove2me | Theorems.hex_dd.hex_b1.Thm_Formalism_IndefR_Tow_SobPf_Avg_contDiff_avgTerm
-- name    : Formalism.IndefR.Tow.SobPf.Avg.contDiff_avgTerm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:31:39.062488+00:00
-- url     : https://prove2.me/theorems/ddb141ba-f265-5e0e-96b6-d64108ed54c8
-- title:
--   Avg: cont Diff avg Term
-- statement:
--   The Avg construction uses the cont Diff avg Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/PdsEqIteratedFDeriv.lean#L127-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/PdsEqIteratedFDeriv.lean#L127-L142

import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
import Definitions.hex_6d.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_PdsEqIteratedFDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {w : H}
  (p : (Fin n → Fin n → ℂ) → ℂ)
variable {p}

theorem Formalism.IndefR.Tow.SobPf.Avg.contDiff_avgTerm (hG : IsUnit G.det) (hπ : IsGRep G π) (hw : SmoothVec (lieG G) π w) {d : ℕ}
    {Xs : Fin d → Matrix (Fin n) (Fin n) ℂ} (hXs : ∀ i, Xs i ∈ lieG G) {k : Fin n → Fin n → ℂ}
    (hk : Matrix.of k ∈ Formalism.QuantumDeterminants.UH G) : ContDiff ℝ ∞ fun t => avgTerm π p w Xs t k := by sorry
