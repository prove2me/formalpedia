-- Prove2me | Theorems.hex_e0.hex_4b.Thm_P2M_Formalism_MainNotions_BridgeLemma__sum_fibre_inv_card_stabilizer_a3aee00d35a9
-- name    : P2M_Formalism_MainNotions_BridgeLemma__sum_fibre_inv_card_stabilizer_a3aee00d35a9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:01:05.517893+00:00
-- url     : https://prove2.me/theorems/e04bc91f-bb85-57f3-b326-bbbed13e84e4
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  sum fibre inv card stabilizer a3aee00d35a9: P2 M Formalism Main Notions Bridge Lemma  sum fibre inv card stabilizer a3aee00d35a9
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  sum fibre inv card stabilizer a3aee00d35a9 construction uses the P2 M Formalism Main Notions Bridge Lemma  sum fibre inv card stabilizer a3aee00d35a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/CardOrbitMulCardStabilizer.lean#L29-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/CardOrbitMulCardStabilizer.lean#L29-L101

import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure
import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open MulAction
variable {Γ 𝒳 𝒴 : Type} [Group Γ] [MulAction Γ 𝒳] [MulAction Γ 𝒴]

theorem P2M_Formalism_MainNotions_BridgeLemma__sum_fibre_inv_card_stabilizer_a3aee00d35a9 (m : 𝒳 → 𝒴) (hm : ∀ (γ : Γ) x, m (γ • x) = γ • m x) (R : Set 𝒳)
    (hR : ∀ (γ : Γ), ∀ x ∈ R, γ • x ∈ R) (s : Finset 𝒳) (hsR : ∀ x ∈ s, x ∈ R)
    (hs : ∀ x ∈ R, ∃! y, y ∈ s ∧ ∃ γ : Γ, γ • y = x) (M : 𝒴) (hA : Finite (stabilizer Γ M))
    (hfin : {x | x ∈ R ∧ m x = M}.Finite) [DecidablePred fun y : 𝒳 => ∃ γ : Γ, γ • M = m y] :
    ∑ y ∈ s.filter (fun y => ∃ γ : Γ, γ • M = m y), ((Nat.card (stabilizer Γ y) : ℕ) : ℝ)⁻¹ =
      ({x | x ∈ R ∧ m x = M}.ncard : ℝ) / (Nat.card (stabilizer Γ M) : ℝ) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«sum_fibre_inv_card_stabilizer» := P2M_Formalism_MainNotions_BridgeLemma__sum_fibre_inv_card_stabilizer_a3aee00d35a9
