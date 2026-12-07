-- Prove2me | Theorems.hex_ef.hex_75.Thm_UpperTheory_exists_compact_subgroup_character
-- name    : UpperTheory.exists_compact_subgroup_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:22.01818+00:00
-- url     : https://prove2.me/theorems/ef75efff-d364-594b-b8c3-fa36c906efdf
-- title:
--   Upper Theory: exists compact subgroup character
-- statement:
--   The Upper Theory construction uses the exists compact subgroup character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsCompactSubgroupCharacter.lean#L137-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsCompactSubgroupCharacter.lean#L137-L179

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
import Definitions.hex_ec.hex_56.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsCompactSubgroupCharacter
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny

theorem UpperTheory.exists_compact_subgroup_character :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 →
        ∀ (v : Pl F) (ψ : AddChar (Fv F v) ℂ), Continuous ψ → ψ ≠ 1 → ∀ U ∈ 𝓝 (0 : Fin n → Fv F v ⊗[F] E),
        ∃ L : AddSubgroup (Fin n → Fv F v ⊗[F] E), IsCompact (L : Set (Fin n → Fv F v ⊗[F] E)) ∧
          IsOpen {x | ∀ y ∈ L, ψ (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (pairV σ J v x y)) = 1} ∧
          IsClosed {x | ∀ y ∈ L, ψ (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (pairV σ J v x y)) = 1} ∧
          {x | ∀ y ∈ L, ψ (Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (pairV σ J v x y)) = 1} ⊆ U := by sorry
