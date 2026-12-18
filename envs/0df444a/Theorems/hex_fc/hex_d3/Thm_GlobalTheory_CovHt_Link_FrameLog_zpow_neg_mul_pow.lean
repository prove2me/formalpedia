-- Prove2me | Theorems.hex_fc.hex_d3.Thm_GlobalTheory_CovHt_Link_FrameLog_zpow_neg_mul_pow
-- name    : GlobalTheory.CovHt.Link.FrameLog.zpow_neg_mul_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:48:42.376313+00:00
-- url     : https://prove2.me/theorems/fcd317ed-91a4-5878-9d34-87b2e09393c5
-- title:
--   Frame Log: zpow neg mul pow
-- statement:
--   The Frame Log construction uses the zpow neg mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L13-L14

import Mathlib
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Definitions.hex_cf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog

theorem GlobalTheory.CovHt.Link.FrameLog.zpow_neg_mul_pow {G : Type} [Group G] (a : G) (t U : ℤ) (K : ℕ) : a ^ (-(t * K * U)) = (a ^ (-(t * U))) ^ K := by sorry
