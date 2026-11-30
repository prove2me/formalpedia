-- Prove2me | Theorems.hex_f2.hex_48.Thm_Formalism_MainNotions_flipTwoThree_b_chain_le
-- name    : Formalism.MainNotions.flipTwoThree.b_chain_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:27:12.408943+00:00
-- url     : https://prove2.me/theorems/f2488be7-be51-584f-8b99-df74be45a02c
-- title:
--   flip Two Three: b chain le
-- statement:
--   The flip Two Three construction uses the b chain le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L554-L572
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L554-L572

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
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
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_chain_le (D : D7) (u : D.what₂.Word) (hK : ∀ i, i < D.R.m → (D.fm u).KRat i)
    (v : InfinitePlace D.what₂.LL) (e : ℕ → ℝ)
    (h : ∀ i (hi : i < D.R.m),
      opSqPl D ((D.fm u).lat i) ((D.fm u).lat (i + 1)) v ((D.fm u).KL i (hK i hi)) ≤ Real.exp (e i)) :
    ∀ j (hj : j ≤ D.R.m), opSqPl D ((D.fm u).lat 0) ((D.fm u).lat j) v (chainL D u hK j hj) ≤
      Real.exp (∑ i ∈ Finset.range j, e i) := by sorry
