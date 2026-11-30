-- Prove2me | Theorems.hex_de.hex_d0.Thm_GlobalTheory_IsoTriv_Incl_inclSt_of_lim
-- name    : GlobalTheory.IsoTriv.Incl.inclSt_of_lim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:25:26.17184+00:00
-- url     : https://prove2.me/theorems/ded0eba2-7671-54fd-b961-f6f491bd373e
-- title:
--   Incl: incl St of lim
-- statement:
--   The Incl construction uses the incl St of lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionIntegralOfLimitSteps.lean#L77-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnInclusionIntegralOfLimitSteps.lean#L77-L98

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_ab.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionIntegralOfLimitSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.Incl
open NumberField IsDedekindDomain MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.LawLog GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns

theorem GlobalTheory.IsoTriv.Incl.inclSt_of_lim (hAct : LimActSt) (hPt : LimPtSt) (hFr : LimFrameSt) : InclSt := by sorry
