-- Prove2me | Theorems.hex_e2.hex_72.Thm_GlobalTheory_LevelSeries_isDict_cover_of_isUnif
-- name    : GlobalTheory.LevelSeries.isDict_cover_of_isUnif
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T08:46:43.467782+00:00
-- url     : https://prove2.me/theorems/e2721ad6-06b2-56e4-b928-d9cb4c1784b9
-- title:
--   Level Series: is Dict cover of is Unif
-- statement:
--   The Level Series construction uses the is Dict cover of is Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniformisedCoverIsDictionaryFrameCompatible.lean#L37-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UniformisedCoverIsDictionaryFrameCompatible.lean#L37-L59

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCcIsEquivAtSerOfOneMapRowOfFive
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfBaseEq
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UniformisedCoverIsDictionaryFrameCompatible
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
open GlobalTheory GlobalTheory.LevelSeries

theorem GlobalTheory.LevelSeries.isDict_cover_of_isUnif {D : D7} (T : CoreJ D) (hL : LawsJ T) (j : ℕ) (hj : InR D j) (W : HSp D)
    (hV : T.V j T.σ₀ = W) (hr : W.rank = D.R.r) (C : Cover T j T.σ₀) (hC : C.IsUnif) (hGE : GoodEmb C.d.c₂ C.σ₂) :
    IsDict C.U₂ W hr (castDict hV C.dict₂) (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ T.iota j)
        (T.x₀ j T.σ₀) := by sorry
