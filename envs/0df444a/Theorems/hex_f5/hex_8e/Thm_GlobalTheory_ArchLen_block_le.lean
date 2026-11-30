-- Prove2me | Theorems.hex_f5.hex_8e.Thm_GlobalTheory_ArchLen_block_le
-- name    : GlobalTheory.ArchLen.block_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:24:15.274546+00:00
-- url     : https://prove2.me/theorems/f58eb173-79b8-526e-b1a6-f66989e83562
-- title:
--   Arch Len: block le
-- statement:
--   The Arch Len construction uses the block le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L116-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L116-L172

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChangeStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArchLen
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ArchLen.block_le {g : ℕ} (Ψ : Finset (E →+* ℂ))
    (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) (ty : Fin g → (E →+* ℂ))
    (Hm : Matrix (Fin g) (Fin g) ℂ) (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re)
    (hb : ∀ i j, ty i ≠ ty j → Hm i j = 0) (z : Fin g → ℂ) (m : Ψ → ℝ)
    (h : ∀ a : 𝓞 E, (hermForm Hm (fun j => ty j (a : E) * z j) (fun j => ty j (a : E) * z j)).re =
      ∑ τ : Ψ, ‖τ.1 (a : E)‖ ^ 2 * m τ) (ρ : E →+* ℂ) (τ' : Ψ)
    (hρ : τ'.1 = ρ ∨ ComplexEmbedding.conjugate τ'.1 = ρ) :
    (hermForm Hm (fun j => if ty j = ρ then z j else 0) (fun j => if ty j = ρ then z j else 0)).re ≤ m τ' := by sorry
