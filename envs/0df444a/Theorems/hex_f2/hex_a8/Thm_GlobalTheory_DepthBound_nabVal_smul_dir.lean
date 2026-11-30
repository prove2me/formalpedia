-- Prove2me | Theorems.hex_f2.hex_a8.Thm_GlobalTheory_DepthBound_nabVal_smul_dir
-- name    : GlobalTheory.DepthBound.nabVal_smul_dir
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:29:32.769184+00:00
-- url     : https://prove2.me/theorems/f2a8a971-d78d-5ecd-a1c9-fec798779aed
-- title:
--   Depth Bound: nab Val smul dir
-- statement:
--   The Depth Bound construction uses the nab Val smul dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValLeOfMemSpan.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValLeOfMemSpan.lean#L78-L83

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] {k : Type} [CommRing k] [Algebra ℚ k]
  [Algebra R k] (B : FB R d O) (h : PS k 2 d)

theorem GlobalTheory.DepthBound.nabVal_smul_dir (w0 : O) (q : ℕ) (f : PS k 1 d) {ι : Type} [Fintype ι] (c : ι → k) (u : ι → Fin d → k)
    (mo : ι →₀ ℕ) : B.nabVal k h w0 q f (fun l => c l • u l) (MvPolynomial.monomial mo 1) =
      (∏ l, c l ^ mo l) * B.nabVal k h w0 q f u (MvPolynomial.monomial mo 1) := by sorry
