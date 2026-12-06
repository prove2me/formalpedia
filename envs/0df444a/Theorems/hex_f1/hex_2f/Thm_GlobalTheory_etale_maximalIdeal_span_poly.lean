-- Prove2me | Theorems.hex_f1.hex_2f.Thm_GlobalTheory_etale_maximalIdeal_span_poly
-- name    : GlobalTheory.etale_maximalIdeal_span_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:06:55.711492+00:00
-- url     : https://prove2.me/theorems/f12fe70e-1ba5-57fa-89d8-37676cac4e5e
-- title:
--   Global Theory: etale maximal Ideal span poly
-- statement:
--   The Global Theory construction uses the etale maximal Ideal span poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealGeneratedByPoly.lean#L97-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealGeneratedByPoly.lean#L97-L151

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealGeneratedByPoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.etale_maximalIdeal_span_poly (k A R : Type) [CommRing k] [CommRing A] [CommRing R]
    [IsLocalRing R] [Algebra A R] (φ : MvPolynomial (Fin 1) k →+* A) (hφ : φ.Etale)
    (e : A →+* ℂ) (he : Function.Injective (e.comp (φ.comp MvPolynomial.C)))
    (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime R q] (hq : q = RingHom.ker e) :
    ∃ P : Polynomial k, IsLocalRing.maximalIdeal R = Ideal.span {algebraMap A R
        (P.eval₂ (φ.comp MvPolynomial.C) (φ (MvPolynomial.X 0)))} ∧
      (P = 0 ∨ P.derivative.eval₂ (e.comp (φ.comp MvPolynomial.C)) (e (φ (MvPolynomial.X 0))) ≠ 0) := by sorry
