-- Prove2me | Theorems.hex_fa.hex_08.Thm_GlobalTheory_NRows_AtPt_exists_wit
-- name    : GlobalTheory.NRows.AtPt.exists_wit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:21:49.192671+00:00
-- url     : https://prove2.me/theorems/fa08f5dc-6613-58d4-a0a2-ce555c527342
-- title:
--   At Pt: exists wit
-- statement:
--   The At Pt construction uses the exists wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinkedBundlePropertyAfterLargeBaseCoreProperty.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinkedBundlePropertyAfterLargeBaseCoreProperty.lean#L66-L73

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_7a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotLargeBaseConditionDisjoint
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Definitions.hex_e4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsEOfHeq
import Definitions.hex_68.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinkedBundlePropertyAfterLargeBaseCoreProperty
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_38.hex_47.Thm_GlobalTheory_WitnessMove_exists_wit
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.AtPt
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.Fc NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {hL : GlobalTheory.Published.LocalLanglandsGL}
variable {N : NExt hL} {S : SExt} {Γ : GeoP} {P : LayP hL}
set_option maxHeartbeats 2000000

theorem GlobalTheory.NRows.AtPt.exists_wit (hN : OverNE N) (H : WitMv (prmR N S Γ).s) {K : Ctx} (β : BPt K)
    (hβ : β.Is (sAnd (IsGoodE (prmR N S Γ).s) (memberProperty P))) :
    ∃ q : WPt (prmR N S Γ).s K, q.Is β.D β.O ∧ EntC q.x.ker ∧ AtWit (p := prmR N S Γ) P q := by sorry
