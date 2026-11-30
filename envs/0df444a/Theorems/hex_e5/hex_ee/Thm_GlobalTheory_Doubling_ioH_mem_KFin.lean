-- Prove2me | Theorems.hex_e5.hex_ee.Thm_GlobalTheory_Doubling_ioH_mem_KFin
-- name    : GlobalTheory.Doubling.ioH_mem_KFin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:49:10.957593+00:00
-- url     : https://prove2.me/theorems/e5ee97bd-9dce-438d-a26e-421e606c5810
-- title:
--   Doubling: io H mem KFin
-- statement:
--   The Doubling construction uses the io H mem KFin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsAHEqOfMemRatPts.lean#L433-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsAHEqOfMemRatPts.lean#L433-L436

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable (σ Q)
variable {σ Q} {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)}
omit [NumberField E]
variable (h : Q = dblGram finSumFinEquiv J)

theorem GlobalTheory.Doubling.ioH_mem_KFin {v : HeightOneSpectrum (𝓞 F)} {g g' : GLoc σ J v} :
    ioH _ σ h (g, g') ∈ KFin σ Q L v ↔ g ∈ stabLoc σ J L v ∧ g' ∈ stabLoc σ J L v := by sorry
