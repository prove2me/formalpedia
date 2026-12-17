-- Prove2me | Theorems.hex_ec.hex_62.Thm_GlobalTheory_SlopeDesc_rank_cuspOn_eq
-- name    : GlobalTheory.SlopeDesc.rank_cuspOn_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:22:44.191935+00:00
-- url     : https://prove2.me/theorems/ec62b878-e3a6-5296-a64c-5e3f79851b6e
-- title:
--   Slope Desc: rank cusp On eq
-- statement:
--   The Slope Desc construction uses the rank cusp On eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanGeTransferDictionary.lean#L124-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanGeTransferDictionary.lean#L124-L144

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyKeySecOfFamily
import Definitions.hex_57.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValuesStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionary
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.FieldBC GlobalTheory.FieldBCModel GlobalTheory.FlatLine GlobalTheory.OneMapAll Filter
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.SlopeDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
  {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {U' : ∀ σ : c'.F →+* ℂ, Unf Xo c' σ r} {xr : ℝ}
variable (hU : UnifOf U xr) (hU' : UnifOf U' xr) (hκ : Nonempty (GlobalTheory.ShFam.KeySec Xo c)) (hpq : 1 ≤ Dw.p + Dw.q)
  {G : WTZ E} (hG : Decr Dw G) {Z : Comp Xo c} {Z' : Comp Xo c'} (hZ : rulBC hle (idem Z) = idem Z')
  {d N : ℕ} {b bs : Fin d → c'.F} (hN : N ≠ 0) (hd : IsDual hle N b bs)
  (hb : ∀ (e : Ix Dw → ℤ), ∀ f' ∈ AllWt.secZ Xo c' e, ∃ fs : Fin d → Rul Xo c, (∀ j, fs j ∈ AllWt.secZ Xo c e) ∧
    f' = ∑ j, b j • rulBC hle (fs j))
include hU hU' hκ hpq hG hZ hN hd hb

theorem GlobalTheory.SlopeDesc.rank_cuspOn_eq (hs : ∀ x : c'.F, ∃ a : Fin d → c.F, x = ∑ j, incF c c' hle (a j) * b j) :
    Module.rank c'.F (cuspOn U' Z' G) = Module.rank c.F (cuspOn U Z G) := by sorry
