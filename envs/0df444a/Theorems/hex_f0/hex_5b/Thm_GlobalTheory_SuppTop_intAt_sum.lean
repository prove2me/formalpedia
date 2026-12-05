-- Prove2me | Theorems.hex_f0.hex_5b.Thm_GlobalTheory_SuppTop_intAt_sum
-- name    : GlobalTheory.SuppTop.intAt_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:21:29.630103+00:00
-- url     : https://prove2.me/theorems/f05b8c12-a4e1-5b9d-807f-fa6c8d0d2812
-- title:
--   Supp Top: int At sum
-- statement:
--   The Supp Top construction uses the int At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumSupportDivLatticeFinal.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumSupportDivLatticeFinal.lean#L15-L17

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory GlobalTheory.SuppTop
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.SuppTop.intAt_sum {ι : Type} (P : HeightOneSpectrum (𝓞 E)) (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, IntAt P (f i)) :
    IntAt P (∑ i ∈ s, f i) := by sorry
