-- Prove2me | Theorems.hex_f5.hex_3b.Thm_GlobalTheory_QCoh_spanStalks_of_forall_exists_affine
-- name    : GlobalTheory.QCoh.spanStalks_of_forall_exists_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:34:35.017641+00:00
-- url     : https://prove2.me/theorems/f53b33fa-2c60-41ee-bec0-c05f8816dbf8
-- title:
--   QCoh: span Stalks of forall exists affine
-- statement:
--   The QCoh construction uses the span Stalks of forall exists affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean#L297-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean#L297-L309

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
open GlobalTheory.QCoh
variable {X : Scheme.{0}} {F G : X.Modules} {ι : Type}

theorem GlobalTheory.QCoh.spanStalks_of_forall_exists_affine [F.IsQuasicoherent] (s : ι → Γ(F, ⊤))
    (h : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      Submodule.span Γ(X, V) (Set.range fun i => resM F (le_top : V ≤ ⊤) (s i)) = ⊤) : SpanStalks s := by sorry
