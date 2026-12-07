-- Prove2me | Theorems.hex_e0.hex_cd.Thm_PositivityTheory_ThKF_absMax
-- name    : PositivityTheory.ThKF.absMax
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:06.2465+00:00
-- url     : https://prove2.me/theorems/e0cd721a-609d-547c-9e10-a33303f5a18c
-- title:
--   Th KF: abs Max
-- statement:
--   The Th KF construction uses the abs Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RinfZero.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/RinfZero.lean#L12-L33

import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_Cartier_SecMaps_on
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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

theorem PositivityTheory.ThKF.absMax {Q Q' P ι : Type} [AddCommGroup Q] [Module ℂ Q] [AddCommGroup Q'] [Module ℂ Q'] [AddCommGroup P] [Module ℂ P]
    {p : Q →ₗ[ℂ] P} {p' : Q' →ₗ[ℂ] P} {S : Submodule ℂ Q} {S' : Submodule ℂ Q'} {R : ι → Q → Q → Prop} {R' : ι → Q' → Q' → Prop}
    (on : S.map p = ⊤) (on' : S'.map p' = ⊤) (ex : ∀ i, ∀ x ∈ S, ∃ y, R i x y) (ex' : ∀ i, ∀ x ∈ S', ∃ y, R' i x y)
    (z : ∀ i, R i 0 0) (z' : ∀ i, R' i 0 0)
    (eqv : ∀ i, ∀ x ∈ S, ∀ x' ∈ S', ∀ y y', R i x y → R' i x' y' → p x = p' x' → p y = p' y')
    (irr : ∀ N : Submodule ℂ P, (∀ i, ∀ x ∈ S, ∀ y, R i x y → p x ∈ N → p y ∈ N) → N = ⊥ ∨ N = ⊤) :
    ((∀ i, ∀ x ∈ S, ∀ y, R i x y → p x = 0 → p y = 0) ∧
      ∀ N ≤ S, (∀ i, ∀ x ∈ N, ∀ y, R i x y → y ∈ N) → N.map p = ⊥ ∨ N.map p = ⊤) ∧
    (∀ i, ∀ x ∈ S', ∀ y, R' i x y → p' x = 0 → p' y = 0) ∧
      ∀ N ≤ S', (∀ i, ∀ x ∈ N, ∀ y, R' i x y → y ∈ N) → N.map p' = ⊥ ∨ N.map p' = ⊤ := by sorry
