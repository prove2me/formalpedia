-- Prove2me | Theorems.hex_e0.hex_6f.Thm_P2M_PositivityTheory_RgJS_CauchySplitting___split_bd711e746eca
-- name    : P2M_PositivityTheory_RgJS_CauchySplitting___split_bd711e746eca
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:28.924715+00:00
-- url     : https://prove2.me/theorems/e06f1a6e-589f-529a-8d22-e15750646fa8
-- title:
--   P2 M Positivity Theory Rg JS Cauchy Splitting   split bd711e746eca: P2 M Positivity Theory Rg JS Cauchy Splitting   split bd711e746eca
-- statement:
--   The P2 M Positivity Theory Rg JS Cauchy Splitting   split bd711e746eca construction uses the P2 M Positivity Theory Rg JS Cauchy Splitting   split bd711e746eca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L47-L54

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_da.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLocalisation_PolyMulGaussianLeConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Classical
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.CauchySplitting
variable {ι L : Type} [Zero L]

theorem P2M_PositivityTheory_RgJS_CauchySplitting___split_bd711e746eca (F : ι → L → ℂ) (h0 : ∀ w, F w 0 = 1) (a : ι) (T : Finset ι) (ha : a ∉ T)
    (l : {l : ι →₀ L // l.support ⊆ insert a T}) :
    Φ F l.1 = Φ F (splitE a T ha l).1.1 * F a (splitE a T ha l).2 := by sorry

alias «PositivityTheory».«RgJS».«CauchySplitting».«Φ_split» := P2M_PositivityTheory_RgJS_CauchySplitting___split_bd711e746eca
