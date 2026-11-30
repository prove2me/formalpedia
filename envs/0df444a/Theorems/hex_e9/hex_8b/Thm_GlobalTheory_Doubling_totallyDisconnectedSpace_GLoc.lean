-- Prove2me | Theorems.hex_e9.hex_8b.Thm_GlobalTheory_Doubling_totallyDisconnectedSpace_GLoc
-- name    : GlobalTheory.Doubling.totallyDisconnectedSpace_GLoc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:11:03.746491+00:00
-- url     : https://prove2.me/theorems/e98b4605-f1c7-5714-9ab2-2f30b5450753
-- title:
--   Doubling: totally Disconnected Space GLoc
-- statement:
--   The Doubling construction uses the totally Disconnected Space GLoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonarchimedeanGroupOfIsCompactIsOpen.lean#L75-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonarchimedeanGroupOfIsCompactIsOpen.lean#L75-L83

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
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
open scoped TensorProduct NNReal Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
variable {m : ℕ} (J : Matrix (Fin m) (Fin m) E)

theorem GlobalTheory.Doubling.totallyDisconnectedSpace_GLoc (v : HeightOneSpectrum (𝓞 F)) : TotallyDisconnectedSpace (GLoc σ J v) := by sorry
