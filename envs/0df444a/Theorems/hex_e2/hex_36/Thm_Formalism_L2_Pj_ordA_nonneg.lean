-- Prove2me | Theorems.hex_e2.hex_36.Thm_Formalism_L2_Pj_ordA_nonneg
-- name    : Formalism.L2.Pj.ordA_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:35.245732+00:00
-- url     : https://prove2.me/theorems/e2360804-f7b1-5e53-9e27-2789f25ae753
-- title:
--   Pj: ord A nonneg
-- statement:
--   The Pj construction uses the ord A nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftSec.lean#L181-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftSec.lean#L181-L219

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} {hs : ∀ ζ, SecPt ζ (y ζ)} {g0 : B.Cusp j wF}

theorem Formalism.L2.Pj.ordA_nonneg {S : Scal B} (hCurve : (secQ y hs g0).InCurve) (hTie : (secQ y hs g0).InTie S)
    (z : ↥(HK (xplus X E hM) la G.w wF)) (ζ : PtsG G la)
    (h : 0 ≤ nval (hs ζ).T.V 1 ((hs ζ).lift (z : Lw (xplus X E hM) la G.w))) :
    0 ≤ (secQ y hs g0).ordA ζ (toA0K (xplus X E hM) la G.w wF z) := by sorry
