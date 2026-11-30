-- Prove2me | Theorems.hex_fa.hex_3f.Thm_GlobalTheory_RealWeil_FourierConjProductVanishing_star_mem_opSet
-- name    : GlobalTheory.RealWeil.FourierConjProductVanishing.star_mem_opSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:34:58.241713+00:00
-- url     : https://prove2.me/theorems/fa3fd16d-cd13-545c-9106-2ceb511f431b
-- title:
--   Fourier Conj Product Vanishing: star mem op Set
-- statement:
--   The Fourier Conj Product Vanishing construction uses the star mem op Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurEquivariantIsometryScalar.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurEquivariantIsometryScalar.lean#L124-L133

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_56.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurEquivariantIsometryScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open MeasureTheory GlobalTheory.RealWeil
noncomputable section
open Complex
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Real FourierTransform ContDiff SchwartzMap
open GlobalTheory GlobalTheory.RealWeil GlobalTheory.RealWeil.FourierConjProductVanishing
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {l : Type} [Fintype l]

theorem GlobalTheory.RealWeil.FourierConjProductVanishing.star_mem_opSet : ∀ A ∈ opSet l, star A ∈ opSet l := by sorry
