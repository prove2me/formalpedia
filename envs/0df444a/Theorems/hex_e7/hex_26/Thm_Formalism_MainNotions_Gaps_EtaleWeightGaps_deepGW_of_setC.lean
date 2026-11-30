-- Prove2me | Theorems.hex_e7.hex_26.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_deepGW_of_setC
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.deepGW_of_setC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:58:01.96082+00:00
-- url     : https://prove2.me/theorems/e72620a4-d17a-54f1-8228-62f22ac16eab
-- title:
--   Etale Weight Gaps: deep GW of set C
-- statement:
--   The Etale Weight Gaps construction uses the deep GW of set C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/VanishingOrderLeWeightSize.lean#L197-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/VanishingOrderLeWeightSize.lean#L197-L207

import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_a2.hex_4d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VanishingOrderLeWeightSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.SizeBoundsAlt
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.deepGW_of_setC (large₂ : SizeData₂ D) (X : PJ D B P j) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData X ka wL wF) (S : Scal B) (CRm : ℝ) (T nP nW : ℕ) (h0 CK C1 A1 c Gc Prw Ch Ah Cf Af CG AG CL AL Pd : ℝ)
    (hC : SetC large₂ X CK C1 A1 ka wL wF T nP nW h0)
    (hT : G.Tied large₂ S CRm T c Gc Prw Ch Ah Cf Af) (hI : DeepIn X ka large₂ CG AG Pd) (hG0 : 0 ≤ Gc) (hP0 : 0 ≤ Prw)
    (hlat : WeightAlgebra.adm1 B) (hLAM : LAMw large₂ B CL AL) (hS2 : WeightFamilies.adm2 large₂ B CG AG) :
    Summable (fun la => (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * X.lN la) ∧
      ∑' la, (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * X.lN la ≤
        G.rz * ((2 * Gc + Prw + WeightFamilies.PP0v D large₂ CL AL * (1 + Real.log ka.size) + 3 / 2 * (Pd + PO D large₂)) * ka.size) := by sorry
