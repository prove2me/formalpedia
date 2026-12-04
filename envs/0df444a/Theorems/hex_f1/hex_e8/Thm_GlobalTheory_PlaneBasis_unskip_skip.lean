-- Prove2me | Theorems.hex_f1.hex_e8.Thm_GlobalTheory_PlaneBasis_unskip_skip
-- name    : GlobalTheory.PlaneBasis.unskip_skip
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:23.113718+00:00
-- url     : https://prove2.me/theorems/f1e87573-e4b3-553e-8682-fe6ab4f1bacb
-- title:
--   Plane Basis: unskip skip
-- statement:
--   The Plane Basis construction uses the unskip skip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L68-L69

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.PlaneBasis

theorem GlobalTheory.PlaneBasis.unskip_skip {i₀ i₁ : ℕ} (h : i₀ < i₁) (j : ℕ) : unskip i₀ i₁ (skip i₀ i₁ j) = j := by sorry
