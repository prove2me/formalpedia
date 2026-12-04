-- Prove2me | Theorems.hex_ff.hex_4d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_combHyps_inhabited_of_num
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.combHyps_inhabited_of_num
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:59.436868+00:00
-- url     : https://prove2.me/theorems/ff4d2fe9-f5f3-50c1-882f-9505652edd55
-- title:
--   Inh: comb Hyps inhabited of num
-- statement:
--   The Inh construction uses the comb Hyps inhabited of num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L1038-L1048
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L1038-L1048

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.combHyps_inhabited_of_num {D : D7} (K : Type) [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O)
    (τ0 : D.what₂.Tau) (large₂ : SizeData₂ D) (Kc : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR CT G0 PH Prw Pet Pd h0 : ℝ)
    (ka wL wF : WeightFamilies.Wt D D.R.m) (T nP nW : ℕ)
    (hN : NumRun large₂ (provS D K e (SgOf τ0 (wL.aP τ0 (lastP D D.R.m)) wL.n)) Kc H Ch Ah Cq Aq C2 A2 CR CT G0 PH Prw Pet Pd
      ka wL wF T nP nW h0 τ0) :
    ∃ (P : ModuliIntegralCharts.Prov D) (X : Prov D (provS D K e (SgOf τ0 (wL.aP τ0 (lastP D D.R.m)) wL.n)) P)
      (S : Scal (provS D K e (SgOf τ0 (wL.aP τ0 (lastP D D.R.m)) wL.n)))
      (G : GlobalFamilyData (X D.R.m (h1m D) le_rfl) ka wL wF) (Qf : ∀ la, LocalPointData G la),
      CombHyps large₂ X Kc H Ch Ah Cq Aq C2 A2 CR CT D.R.m (h1m D) le_rfl S ka wL wF T nP nW h0 0 G G0 PH Prw Pet Pd Qf := by sorry
