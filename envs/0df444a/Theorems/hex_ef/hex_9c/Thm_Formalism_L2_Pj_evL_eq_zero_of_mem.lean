-- Prove2me | Theorems.hex_ef.hex_9c.Thm_Formalism_L2_Pj_evL_eq_zero_of_mem
-- name    : Formalism.L2.Pj.evL_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:29:46.713723+00:00
-- url     : https://prove2.me/theorems/ef9c64f2-90fb-549d-ac8c-b53349c44654
-- title:
--   Pj: ev L eq zero of mem
-- statement:
--   The Pj construction uses the ev L eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftLoc.lean#L225-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftLoc.lean#L225-L235

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_b3.hex_97.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLoc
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
  {y : PtsG G la → E.Pt' la}
variable (hs : ∀ ζ, SecPt ζ (y ζ))

theorem Formalism.L2.Pj.evL_eq_zero_of_mem {u : LamL hs}
    (hu : u ∈ Ideal.span (Set.range fun i : Fin (WeightFamilies.dimY D j) =>
      ιW hs (sfr (xplus X E hM) la G.w i.succ : Lw (xplus X E hM) la G.w))) (ζ : PtsG G la) :
    evL hs ζ u = 0 := by sorry
