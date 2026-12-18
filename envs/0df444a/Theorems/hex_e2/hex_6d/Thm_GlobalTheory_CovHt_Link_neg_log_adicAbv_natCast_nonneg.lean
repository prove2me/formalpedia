-- Prove2me | Theorems.hex_e2.hex_6d.Thm_GlobalTheory_CovHt_Link_neg_log_adicAbv_natCast_nonneg
-- name    : GlobalTheory.CovHt.Link.neg_log_adicAbv_natCast_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:10.274868+00:00
-- url     : https://prove2.me/theorems/e26d22ec-9beb-5c0f-83f1-f74c075a6731
-- title:
--   Link: neg log adic Abv nat Cast nonneg
-- statement:
--   The Link construction uses the neg log adic Abv nat Cast nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLogSumAndPrimeBound.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLogSumAndPrimeBound.lean#L24-L26

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_1e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBound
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
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.neg_log_adicAbv_natCast_nonneg (F : Type) [Field F] [NumberField F] (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ -Real.log (NumberField.HeightOneSpectrum.adicAbv F v (p : F)) := by sorry
