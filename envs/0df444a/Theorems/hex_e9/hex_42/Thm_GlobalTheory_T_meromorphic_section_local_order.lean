-- Prove2me | Theorems.hex_e9.hex_42.Thm_GlobalTheory_T_meromorphic_section_local_order
-- name    : GlobalTheory.T.meromorphic_section_local_order
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:43.523261+00:00
-- url     : https://prove2.me/theorems/e942ce39-c219-58e0-a6b4-4683073b5b1a
-- title:
--   T: meromorphic section local order
-- statement:
--   The T construction uses the meromorphic section local order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicSectionLocalOrderStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicSectionLocalOrderStatement.lean#L11-L12

import Mathlib
import Definitions.hex_02.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicSectionLocalOrder
import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_1c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicSectionLocalOrderStatement
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.meromorphic_section_local_order : ∀ (X : Type) [TopologicalSpace X] [T2Space X] (A : ReciprocityTheory.AnForm.M.FinHolAtlas 1 X) (L : ReciprocityTheory.AnForm.M.LocPot X) (s : X → X → ℂ) (r : ℕ) (m : Fin r → ℕ) (P : Fin r → X), Function.Injective P → (∀ x : X, ∃ ψ : OpenPartialHomeomorph X (Fin 1 → ℂ), ReciprocityTheory.AnForm.M.IsCompatChart A ψ ∧ x ∈ ψ.source ∧ ∃ (n : ℕ) (u : (Fin 1 → ℂ) → ℂ), (∀ᶠ v in 𝓝 (ψ x), DifferentiableAt ℂ u v) ∧ u (ψ x) ≠ 0 ∧ (∀ᶠ v in 𝓝 (ψ x), s x (ψ.symm v) = u v * (v 0 - ψ x 0) ^ n) ∧ (∀ j, P j = x → n = m j) ∧ (x ∉ Set.range P → n = 0)) → ReciprocityTheory.AnForm.M.IsSNC A L s m (fun j => {P j}) := by sorry
