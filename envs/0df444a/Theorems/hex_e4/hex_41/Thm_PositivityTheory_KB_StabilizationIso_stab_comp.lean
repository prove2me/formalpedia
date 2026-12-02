-- Prove2me | Theorems.hex_e4.hex_41.Thm_PositivityTheory_KB_StabilizationIso_stab_comp
-- name    : PositivityTheory.KB.StabilizationIso.stab_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:30.396372+00:00
-- url     : https://prove2.me/theorems/e441b4d5-32c7-5dbc-ac1f-5dc3785cd0ef
-- title:
--   Stabilization Iso: stab comp
-- statement:
--   The Stabilization Iso construction uses the stab comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/BaseChangeStability/BaseChangeBijective.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/BaseChangeStability/BaseChangeBijective.lean#L17-L22

import Definitions.hex_e1.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_KStability
import Definitions.hex_89.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_DedekindSR
import Definitions.hex_39.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_GrpHComp
import Definitions.hex_a5.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_BaseChangeStability_BaseChangeBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StabilizationIso

theorem PositivityTheory.KB.StabilizationIso.stab_comp (R : Type) [CommRing R] {n m k : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) (h : n ≤ k) :
    stab R n k h = (stab R m k h₂).comp (stab R n m h₁) := by sorry
