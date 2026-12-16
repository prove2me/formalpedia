-- Prove2me | Theorems.hex_f4.hex_02.Thm_GlobalTheory_PerRoot_bimul_ext
-- name    : GlobalTheory.PerRoot.bimul_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:40:14.500638+00:00
-- url     : https://prove2.me/theorems/f4027169-8f7e-51c9-b963-56fa158daa29
-- title:
--   Per Root: bimul ext
-- statement:
--   The Per Root construction uses the bimul ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueNthRoots.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueNthRoots.lean#L43-L59

import Mathlib
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonoHom
import Definitions.hex_90.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueNthRoots
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MonoHom
noncomputable section
open GlobalTheory GlobalTheory.PerRoot
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PerRoot.bimul_ext {G : Type} [CommGroup G] {r : ℕ} (e : Module.Basis (Fin r) ℤ X) (f g : X → X → G)
    (hf : ∀ a a' b, f (a + a') b = f a b * f a' b) (hf' : ∀ a b b', f a (b + b') = f a b * f a b')
    (hg : ∀ a a' b, g (a + a') b = g a b * g a' b) (hg' : ∀ a b b', g a (b + b') = g a b * g a b')
    (h : ∀ i j, f (e i) (e j) = g (e i) (e j)) : f = g := by sorry
