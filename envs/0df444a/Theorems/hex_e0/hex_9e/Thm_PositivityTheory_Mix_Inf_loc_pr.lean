-- Prove2me | Theorems.hex_e0.hex_9e.Thm_PositivityTheory_Mix_Inf_loc_pr
-- name    : PositivityTheory.Mix.Inf.loc_pr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:41.39315+00:00
-- url     : https://prove2.me/theorems/e09e0fbf-3a6f-5658-a6b5-50c692fae54c
-- title:
--   Inf: loc pr
-- statement:
--   The Inf construction uses the loc pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/TraceNondeg.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/TraceNondeg.lean#L60-L63

import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_b2.hex_a0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_TraceNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open mixedEmbedding
open scoped Classical
open PositivityTheory.Mix.Inf
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [Fintype κ]

theorem PositivityTheory.Mix.Inf.loc_pr (T : ((κ → AF F) × (κ → AF F)) →ₗ[AF F] ((κ → AF F) × (κ → AF F))) (w : (κ → AF F) × (κ → AF F)) :
    loc T (pr w) = pr (T w) := by sorry
