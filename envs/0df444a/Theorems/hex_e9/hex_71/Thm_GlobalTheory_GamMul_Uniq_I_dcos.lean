-- Prove2me | Theorems.hex_e9.hex_71.Thm_GlobalTheory_GamMul_Uniq_I_dcos
-- name    : GlobalTheory.GamMul.Uniq.I_dcos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:14.582043+00:00
-- url     : https://prove2.me/theorems/e9713f4a-b0c8-5938-a494-e58c4ed5567e
-- title:
--   Uniq: I dcos
-- statement:
--   The Uniq construction uses the I dcos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L215-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L215-L228

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.GamMul.Uniq.I_dcos {N B : Subgroup G} {T : Set (G → ℂ)}
    (hT : ∀ F, F ∈ T ↔ (∀ u ∈ N, ∀ g, F (u * g) = F g) ∧ IsLocallyConstant F ∧
      ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g, F g ≠ 0 → ∃ u ∈ N, ∃ c ∈ C, g = u * c)
    (h2 : ∀ K : Subgroup G, K ≤ B → IsCompact (K : Set G) → IsOpen ((Subtype.val : B → G) ⁻¹' K) →
      IsClopen {g : G | ∃ u ∈ N, ∃ c ∈ K, g = u * c})
    {I : (G → ℂ) → ℂ} (hinv : ∀ F ∈ T, ∀ x ∈ B, I (fun g => F (g * x)) = I F)
    {P : Subgroup G} (hPB : P ≤ B) (hPc : IsCompact (P : Set G))
    (hPo : IsOpen ((Subtype.val : B → G) ⁻¹' P)) {x : G} (hx : x ∈ B) :
    I ((dcos N P x).indicator (fun _ => (1 : ℂ))) = I ((ncos N (cj x P)).indicator (fun _ => (1 : ℂ))) := by sorry
