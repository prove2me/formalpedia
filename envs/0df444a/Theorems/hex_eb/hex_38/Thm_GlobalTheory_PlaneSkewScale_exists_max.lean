-- Prove2me | Theorems.hex_eb.hex_38.Thm_GlobalTheory_PlaneSkewScale_exists_max
-- name    : GlobalTheory.PlaneSkewScale.exists_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:53:50.150193+00:00
-- url     : https://prove2.me/theorems/eb38fa69-74ef-5e69-aab9-9c9d0b10321e
-- title:
--   Plane Skew Scale: exists max
-- statement:
--   The Plane Skew Scale construction uses the exists max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescalePrimitiveInLatticeAtSplitPrimes.lean#L69-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescalePrimitiveInLatticeAtSplitPrimes.lean#L69-L109

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_e2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraLast
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescalePrimitiveInLatticeAtSplitPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewScale
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.PlaneSkewScale.exists_max {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.IsLattice E) {x : Fin n → E} (hx : x ≠ 0)
    (w : HeightOneSpectrum (𝓞 E)) :
    ∃ s₀ : E, s₀ ≠ 0 ∧ s₀ • x ∈ L ∧ ∀ s : E, s • x ∈ L → w.valuation E s ≤ w.valuation E s₀ := by sorry
