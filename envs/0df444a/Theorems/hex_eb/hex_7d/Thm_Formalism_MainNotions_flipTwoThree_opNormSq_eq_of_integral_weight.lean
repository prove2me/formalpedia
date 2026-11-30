-- Prove2me | Theorems.hex_eb.hex_7d.Thm_Formalism_MainNotions_flipTwoThree_opNormSq_eq_of_integral_weight
-- name    : Formalism.MainNotions.flipTwoThree.opNormSq_eq_of_integral_weight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:06:44.811081+00:00
-- url     : https://prove2.me/theorems/eb7d8ad4-3f66-5ec8-aac5-8254c1cba906
-- title:
--   flip Two Three: op Norm Sq eq of integral weight
-- statement:
--   The flip Two Three construction uses the op Norm Sq eq of integral weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2005-L2101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2005-L2101

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.opNormSq_eq_of_integral_weight (D : D7) (u : D.what₂.Word) (X : KerData D u) (hCM : X.ConjMetric) (hG : AdmittedGaloisConjugateKernels X) (Cd : ℝ)
    (h5 : adm5 X Cd) (hS : ThetaSupremumBound D) (hJ : JetInt D) (hv : 0 ≤ D.host.v) (i : ℕ) (hi : i < D.R.m)
    (hth : ∀ s L L', (D.fm u).thFree i s L L' = thetaLocalFactorAtIndex D u i s) (hK : (D.fm u).KRat i)
    (s : D.what₂.LL →+* ℂ) (n : D.what₂.Tau → ℕ) (hn : ∀ τ, ((n τ : ℕ) : ℚ) = absQ (nuLift D u τ i)) :
    opSq D ((D.fm u).lat i) ((D.fm u).lat (i + 1)) s ((D.fm u).KL i hK) ≤
      (Fintype.card ((D.mem u).C.cls (i + 1)) : ℝ) * ((Fintype.card ((D.mem u).C.cls i) : ℝ) * blockB D u Cd i s n) := by sorry
