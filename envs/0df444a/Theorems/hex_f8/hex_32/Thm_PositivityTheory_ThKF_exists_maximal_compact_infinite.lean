-- Prove2me | Theorems.hex_f8.hex_32.Thm_PositivityTheory_ThKF_exists_maximal_compact_infinite
-- name    : PositivityTheory.ThKF.exists_maximal_compact_infinite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:15.170488+00:00
-- url     : https://prove2.me/theorems/f8326dbd-f69e-5423-a84c-24db7d49a365
-- title:
--   Th KF: exists maximal compact infinite
-- statement:
--   The Th KF construction uses the exists maximal compact infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsMaximalCompactInfinite.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsMaximalCompactInfinite.lean#L33-L51

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_40.hex_21.Thm_PositivityTheory_ThK_isCompact_of_units
import Theorems.hex_c8.hex_15.Thm_PositivityTheory_ThK_kc_at_atPlace
import Theorems.hex_94.hex_b2.Thm_PositivityTheory_ThK_kc_closedU
import Theorems.hex_7a.hex_81.Thm_PositivityTheory_ThK_kc_cont_atPlace
import Theorems.hex_da.hex_a6.Thm_PositivityTheory_ThK_kc_cont_mat
import Theorems.hex_af.hex_fa.Thm_PositivityTheory_ThK_kc_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open PositivityTheory.ThK (kc_ring adele_t2Space kc_smul kc_cont_atPlace kc_at_atPlace kc_idem kc_closedU kc_cont_mat isCompact_of_units)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
attribute [local instance] kc_ring adele_t2Space kc_smul

theorem PositivityTheory.ThKF.exists_maximal_compact_infinite :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (X : Spc F E n)
    (τ : ∀ w : InfinitePlace F, EmbOver E w), ∃ K : Subgroup (UA σ X.J), (K : Set (UA σ X.J)) = KInf σ X τ := by sorry
