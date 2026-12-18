-- Prove2me | Theorems.hex_ea.hex_06.Thm_GlobalTheory_CovHt_Link_FrameLog_log_valAt_prod
-- name    : GlobalTheory.CovHt.Link.FrameLog.log_valAt_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:52:29.620043+00:00
-- url     : https://prove2.me/theorems/ea06123c-cc8f-5f10-ac31-a075e2fea016
-- title:
--   Frame Log: log val At prod
-- statement:
--   The Frame Log construction uses the log val At prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L65-L73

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
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {v : HeightOneSpectrum (𝓞 F)} (ε : Ext v) (y : AlgPt Y)

theorem GlobalTheory.CovHt.Link.FrameLog.log_valAt_prod {ι : Type} (s : Finset ι) (u : ι → Y.Fnˣ) (hu : ∀ i ∈ s, UnitAt (below y.1) (u i : Y.Fn)) :
    Real.log (ε.w (valAt y.1 ((∏ i ∈ s, u i : Y.Fnˣ) : Y.Fn))) = ∑ i ∈ s, Real.log (ε.w (valAt y.1 (u i : Y.Fn))) := by sorry
