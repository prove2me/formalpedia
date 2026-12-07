-- Prove2me | Theorems.hex_e8.hex_fc.Thm_GlobalTheory_SplitCoord_UnipDual_unipRad_dual
-- name    : GlobalTheory.SplitCoord.UnipDual.unipRad_dual
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:37:12.012621+00:00
-- url     : https://prove2.me/theorems/e8fc8584-42ec-55a4-9280-ccee58fbf19b
-- title:
--   Unip Dual: unip Rad dual
-- statement:
--   The Unip Dual construction uses the unip Rad dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalOfGammaStabilizer.lean#L51-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalOfGammaStabilizer.lean#L51-L130

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_61.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalOfGammaStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.UnipDual
open GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.EmbChart
variable {R : Type} [Field R] {m : ℕ}
variable (K : Matrix (Fin m) (Fin m) R) (A : Matrix (Ix m) (Ix m) R)

theorem GlobalTheory.SplitCoord.UnipDual.unipRad_dual (R : Type) [Field R] (m n : ℕ) (e : GlobalTheory.SplitCoord.Ix m ≃ Fin n) (K : GL (Fin m) R)
    (N N' : GL (Fin n) R) (hN : N ∈ GlobalTheory.SmGL.unipRad R e)
    (h : (N : Matrix (Fin n) (Fin n) R)ᵀ * GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R) *
      (N' : Matrix (Fin n) (Fin n) R) = GlobalTheory.SplitCoord.gam e (K : Matrix (Fin m) (Fin m) R)) :
    N' ∈ GlobalTheory.SmGL.unipRad R e := by sorry
