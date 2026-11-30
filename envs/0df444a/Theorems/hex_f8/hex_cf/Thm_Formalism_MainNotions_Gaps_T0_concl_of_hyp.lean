-- Prove2me | Theorems.hex_f8.hex_cf.Thm_Formalism_MainNotions_Gaps_T0_concl_of_hyp
-- name    : Formalism.MainNotions.Gaps.T0.concl_of_hyp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:00.791669+00:00
-- url     : https://prove2.me/theorems/f8cfcd49-d252-5fed-8bc0-7a5c218e1759
-- title:
--   T0: concl of hyp
-- statement:
--   The T0 construction uses the concl of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ConclOfHyp.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ConclOfHyp.lean#L15-L28

import Definitions.hex_a9.hex_ae.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QlenEqZeroOfLe
import Definitions.hex_eb.hex_61.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_Thm0ConclOf
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.concl_of_hyp (large₂ : SizeData₂ D) (X : PJ D B P j) (H : KHyp) (C2 A2 CR Bx CT : ℝ) (S : Scal B)
    (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (β : ℝ)
    (r : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (hH : Hyp large₂ X H C2 A2 CR Bx CT S ka wL wF T nP nW h0 nus)
    (hc : 0 ≤ cc D large₂ H.Cc H.Ac H.CRc wL)
    (hr0 : ∀ la, 0 ≤ r la) (hrs : Summable (fun la => r la * X.lN la)) (hrb : (∑' la, r la * X.lN la) ≤ β)
    (hloc : ∀ la (e : ℕ), (T : ℝ) * nus la ≤ (e : ℝ) →
      ∃ L : LocDat X ka la, L.Ok S wL wF T e ∧ L.err T (cc D large₂ H.Cc H.Ac H.CRc wL) ≤ r la) :
    Concl X S ka wL wF T nus β := by sorry
