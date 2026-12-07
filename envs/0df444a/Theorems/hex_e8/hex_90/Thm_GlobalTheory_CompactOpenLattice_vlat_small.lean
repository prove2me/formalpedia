-- Prove2me | Theorems.hex_e8.hex_90.Thm_GlobalTheory_CompactOpenLattice_vlat_small
-- name    : GlobalTheory.CompactOpenLattice.vlat_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:07.162465+00:00
-- url     : https://prove2.me/theorems/e8905802-7700-53e8-a90d-9ab17ea59c51
-- title:
--   Compact Open Lattice: vlat small
-- statement:
--   The Compact Open Lattice construction uses the vlat small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L49-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L49-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenLattice
open Filter Topology GlobalTheory.SchurLin ComplexConjugate
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {κ : Type} [Fintype κ]

theorem GlobalTheory.CompactOpenLattice.vlat_small {ψ : AddChar K ℂ} {x₀ : K} (hx₀ : ψ x₀ ≠ 1) {W : Set (κ → K)} (hW : W ∈ 𝓝 0) :
    ∃ t : K, t ≠ 0 ∧ ((vlat (κ := κ) ψ t : AddSubgroup (κ → K)) : Set (κ → K)) ⊆ W := by sorry
