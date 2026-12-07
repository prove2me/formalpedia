-- Prove2me | Theorems.hex_f6.hex_fc.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Glue_twKer_mono
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Glue.twKer_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:30.843343+00:00
-- url     : https://prove2.me/theorems/f6fc979e-2bcb-55b4-b836-530ec88ee2d6
-- title:
--   Glue: tw Ker mono
-- statement:
--   The Glue construction uses the tw Ker mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetClosedOpenSequence.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedJacquetClosedOpenSequence.lean#L58-L63

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_fa.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupport
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_39.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquiv
import Definitions.hex_f9.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveIntertwinerSubrepEquiv
import Definitions.hex_aa.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetClosedOpenSequence
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_9a.hex_53.Thm_GlobalTheory_IwahoriInj_twKer_mono
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Glue
open GlobalTheory.CompanionTheory.TwistedAverage GlobalTheory.CompanionTheory.PRep.JacExact
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Glue.twKer_mono (ρ : Representation ℂ G V) {U L₁ L₂ : Subgroup G} (θ : U →* ℂˣ) (h₁ : L₁ ≤ U) (h₂ : L₂ ≤ U)
    (h : L₁ ≤ L₂) :
    twKer ρ L₁ (θ.comp (Subgroup.inclusion h₁)) ≤ twKer ρ L₂ (θ.comp (Subgroup.inclusion h₂)) := by sorry
