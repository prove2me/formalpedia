-- Prove2me | Theorems.hex_f8.hex_dd.Thm_GlobalTheory_CompanionTheory_GenCOUP_sum_cU
-- name    : GlobalTheory.CompanionTheory.GenCOUP.sum_cU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:54:10.681987+00:00
-- url     : https://prove2.me/theorems/f8ddceeb-5025-583a-84d7-655959dda7fa
-- title:
--   Gen COUP: sum c U
-- statement:
--   The Gen COUP construction uses the sum c U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L580-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/EvaluationLiftDegreeZero.lean#L580-L590

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_60.hex_7b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialCommutesWeightOperator
import Definitions.hex_5d.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EvaluationLiftDegreeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenCOUP
open CompanionTheory.RgExh.U CompanionTheory.D.LK CompanionTheory.D.LK.Car
open Formalism.REAL (GlRel)
open CompanionTheory.D.DSIC (KRel)
variable {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.GenCOUP.sum_cU {M : Type} [AddCommGroup M] [Module ℂ M] {lev : Fin n → ℕ} (hlev : Monotone lev) {p q : Fin n}
    (hpq : lev p = lev q) (g : Pos n → M) (l : Pos n) (hl : inU lev l) :
    ∑ j, cU lev p q l j • g j =
      (if h : q = l.1.1 then g ⟨(p, l.1.2), hlev.reflect_lt (by rw [hpq, h]; exact hl)⟩ else 0) -
      (if h : l.1.2 = p then g ⟨(l.1.1, q), hlev.reflect_lt (by rw [← hpq, ← h]; exact hl)⟩ else 0) := by sorry
