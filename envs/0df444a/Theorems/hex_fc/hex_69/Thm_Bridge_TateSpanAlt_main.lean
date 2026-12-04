-- Prove2me | Theorems.hex_fc.hex_69.Thm_Bridge_TateSpanAlt_main
-- name    : Bridge.TateSpanAlt.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:57:18.869191+00:00
-- url     : https://prove2.me/theorems/fc691e1a-79a5-501a-bb9c-b0e3a71cb501
-- title:
--   Tate Span Alt: main
-- statement:
--   The Tate Span Alt construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L67-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowerSeriesEvaluation.lean#L67-L109

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt
open Reformulated.AutPerF Formalism
open scoped Formalism.Per

theorem Bridge.TateSpanAlt.main (l : ℕ) [Fact l.Prime] {B L : Type*} [CommRing B] [Field L]
    (e : B ≃+* BdR l (Per.OC l)) (Fil : ℤ → B → Prop)
    (hF : ∀ a x, Fil a x ↔ e x ∈ BdR.fil l (Per.OC l) a) (t : B) (π : BdRPlus l (Per.OC l))
    (hπ : RingHom.ker (BdRPlus.theta l (Per.OC l)) = Ideal.span {π})
    (ht : e t = algebraMap _ _ π) (ι : L →+* B) (hι : ∀ x, Fil 0 (ι x)) :
    ∃ ev : PowerSeries L →+* B,
      (∀ f (M : ℕ), Fil M (ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * t ^ k)) ∧
      (∀ f (M : ℕ), Fil M (ev f) ↔ (PowerSeries.X : PowerSeries L) ^ M ∣ f) ∧ IsUnit t ∧
      (∀ (a : ℤ) (b : B), Fil (a + 1) (t * b) ↔ Fil a b) ∧ ∀ b, (∀ a, Fil a b) → b = 0 := by sorry
