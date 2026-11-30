-- Prove2me | Theorems.hex_f8.hex_b3.Thm_P2M_PositivityTheory_RgUd_T_Nil_Asm_bez__164613038071
-- name    : P2M_PositivityTheory_RgUd_T_Nil_Asm_bez__164613038071
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:45.848589+00:00
-- url     : https://prove2.me/theorems/f8b3ff10-e23a-4749-8470-8991818f77e6
-- title:
--   P2 M Positivity Theory Rg Ud T Nil Asm bez  164613038071: P2 M Positivity Theory Rg Ud T Nil Asm bez  164613038071
-- statement:
--   The P2 M Positivity Theory Rg Ud T Nil Asm bez  164613038071 construction uses the P2 M Positivity Theory Rg Ud T Nil Asm bez  164613038071 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/AevalProdLinearFactors.lean#L95-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/AevalProdLinearFactors.lean#L95-L132

import Mathlib
import Definitions.hex_57.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_AevalProdLinearFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm

theorem P2M_PositivityTheory_RgUd_T_Nil_Asm_bez__164613038071 {M : Type*} [AddCommGroup M] [Module ℂ M] (K : Submodule ℂ M) (R R' : M →ₗ[ℂ] M)
    (hRR : R ∘ₗ R' = LinearMap.id) (hR'R : R' ∘ₗ R = LinearMap.id) (hK : ∀ m ∈ K, R m ∈ K) (c : ℝ) (hc : 1 < c)
    (d : ℕ) (a : List ℝ) (ha : ∀ x ∈ a, 2 * x < d) (ζ : M)
    (h1 : ((a.map fun x => R - ((c ^ x : ℝ) : ℂ) • LinearMap.id).prod : Module.End ℂ M) ζ ∈ K)
    (h2 : ((a.map fun x => ((c ^ (d : ℝ) : ℝ) : ℂ) • R' - ((c ^ x : ℝ) : ℂ) • LinearMap.id).prod : Module.End ℂ M) ζ ∈ K) :
    ζ ∈ K := by sorry

alias «PositivityTheory».«RgUd».«T».«Nil».«Asm».«bez'» := P2M_PositivityTheory_RgUd_T_Nil_Asm_bez__164613038071
