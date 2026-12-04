-- Prove2me | Theorems.hex_fd.hex_69.Thm_GlobalTheory_SplitCentral_mulVec_shift
-- name    : GlobalTheory.SplitCentral.mulVec_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:25.522807+00:00
-- url     : https://prove2.me/theorems/fd699801-a9e9-5d32-ae2b-4f325e6f9f0a
-- title:
--   Split Central: mul Vec shift
-- statement:
--   The Split Central construction uses the mul Vec shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L62-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulScalar.lean#L62-L72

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

theorem GlobalTheory.SplitCentral.mulVec_shift {R : Type} [CommRing R] {n : ℕ} (B M : Matrix (Fin n) (Fin n) R) (e u p : R)
    (h : e * u = e * p) (c c' z y : Fin n → R) (hc : ∀ i, c' i = p * c i)
    (hy : (fun a => e * M.mulVec y a) = fun a => e * B.mulVec (fun i => c i * z i) a) :
    (fun a => e * (u • M).mulVec y a) = fun a => e * B.mulVec (fun i => c' i * z i) a := by sorry
