-- Prove2me | Theorems.hex_fa.hex_75.Thm_GlobalTheory_RowTie_Model_exists_tie
-- name    : GlobalTheory.RowTie.Model.exists_tie
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:29:42.143164+00:00
-- url     : https://prove2.me/theorems/fa753e68-74e4-5491-b6cc-da83905ce66e
-- title:
--   Model: exists tie
-- statement:
--   The Model construction uses the exists tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotIsobaricRigid.lean#L383-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NotIsobaricRigid.lean#L383-L389

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}

theorem GlobalTheory.RowTie.Model.exists_tie (H : Host R) (what₂ : Rows.Data R) (h : Examples₂.NHyp H what₂)
    (τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ) (γ : Fin 2 → PlE H → G H.E (Examples₂.ndToy H what₂ h).Om) :
    ∃ (A : NAut (Examples₂.ndToy H what₂ h)) (T : WDTie _ A), CharLaws _ A ∧ LabTame _ A ∧ RankOneUnitary T ∧
      IsobaricRigid _ A := by sorry
