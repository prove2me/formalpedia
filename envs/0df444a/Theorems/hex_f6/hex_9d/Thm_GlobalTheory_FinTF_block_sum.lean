-- Prove2me | Theorems.hex_f6.hex_9d.Thm_GlobalTheory_FinTF_block_sum
-- name    : GlobalTheory.FinTF.block_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:14:44.009078+00:00
-- url     : https://prove2.me/theorems/f69d4309-1e2e-5453-8bfe-e9a1790a3e5e
-- title:
--   Fin TF: block sum
-- statement:
--   The Fin TF construction uses the block sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L238-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateEigenSubDegreeEq.lean#L238-L269

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.FinTF
variable {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FinTF.block_sum {Γ K : Subgroup G} (ξ : Representation ℂ Γ W)
    (hloc : ∀ x : G, Finite (GlobalTheory.LKLoc.locPart Γ K x)) (f : G → ℂ)
    (hfr : ∀ g, ∀ k ∈ K, f (g * k) = f g) (hfs : (Function.support (fun q : G ⧸ K => f q.out)).Finite)
    (x : G) (w : W) :
    ∑ᶠ h : G ⧸ K, f h.out • ∑ᶠ γ ∈ cosetSet Γ K x (x * h.out), ξ γ w = ∑ᶠ γ : Γ, f (x⁻¹ * γ * x) • ξ γ w := by sorry
