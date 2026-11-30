-- Prove2me | Theorems.hex_f9.hex_a3.Thm_GlobalTheory_TamPos_relIndex_ne_zero
-- name    : GlobalTheory.TamPos.relIndex_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:54:17.993586+00:00
-- url     : https://prove2.me/theorems/f9a32136-d33d-5d36-9643-14f6bb9b27f7
-- title:
--   Tam Pos: rel Index ne zero
-- statement:
--   The Tam Pos construction uses the rel Index ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeIntegralIndex.lean#L240-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeIntegralIndex.lean#L240-L254

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
local notation "F" => maximalRealSubfield E

theorem GlobalTheory.TamPos.relIndex_ne_zero (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E))
    (e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E) (hS : SelfDualLat G Λ) (he : ∀ i, e i ∈ lieLat G Λ)
    (hli : LinearIndependent F e) :
    (Submodule.span (𝓞 F) (Set.range e)).toAddSubgroup.relIndex (lieLat G Λ) ≠ 0 := by sorry
