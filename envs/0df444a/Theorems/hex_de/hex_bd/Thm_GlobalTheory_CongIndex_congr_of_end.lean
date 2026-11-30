-- Prove2me | Theorems.hex_de.hex_bd.Thm_GlobalTheory_CongIndex_congr_of_end
-- name    : GlobalTheory.CongIndex.congr_of_end
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:03:46.708591+00:00
-- url     : https://prove2.me/theorems/debd5664-41ef-57c3-b5c0-d374c4a62bf3
-- title:
--   Cong Index: congr of end
-- statement:
--   The Cong Index construction uses the congr of end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureLeCardMul.lean#L91-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureLeCardMul.lean#L91-L120

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_70.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureLeCardMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongIndex
variable {O A L n : Type} [CommRing O] [CommRing A] [Algebra O A] [Fintype n] [DecidableEq n]
  [AddCommGroup L] [Module O L] (S : Subring A) (ι : L →ₗ[O] (n → A)) (a : A)

theorem GlobalTheory.CongIndex.congr_of_end (g : ℕ) (x y : GL n A)
    (hx : x ∈ Formalism.UG.stabGL (Submodule.span S (Set.range ι)))
    (hy : y ∈ Formalism.UG.stabGL (Submodule.span S (Set.range ι))) (φ ψ θ : L →ₗ[O] L)
    (hφ : ∀ l, ∃ z ∈ Submodule.span S (Set.range ι), (x : Matrix n n A) *ᵥ ι l = ι (φ l) + (g : A) • z)
    (hψ : ∀ l, ∃ z ∈ Submodule.span S (Set.range ι), (y : Matrix n n A) *ᵥ ι l = ι (ψ l) + (g : A) • z)
    (hθ : φ = ψ + g • θ) :
    y⁻¹ * x ∈ GlobalTheory.CongTop.cong (Submodule.span S (Set.range ι)) (g : A) := by sorry
