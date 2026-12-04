-- Prove2me | Theorems.hex_ec.hex_a4.Thm_GlobalTheory_SplitCentral_exists_scalar
-- name    : GlobalTheory.SplitCentral.exists_scalar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:42:51.211253+00:00
-- url     : https://prove2.me/theorems/eca46b92-6934-5a0a-93a4-f528f7ed429c
-- title:
--   Split Central: exists scalar
-- statement:
--   The Split Central construction uses the exists scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L22-L36

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitCentral

theorem GlobalTheory.SplitCentral.exists_scalar {A : Type} [CommRing A] (σ : A →+* A) {n : ℕ} (J : Matrix (Fin n) (Fin n) A)
    (u : A) (hu : u * σ u = 1) :
    ∃ z : Formalism.UG.UJ σ J, ((z : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = u • (1 : Matrix (Fin n) (Fin n) A) := by sorry
