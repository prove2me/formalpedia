-- Prove2me | Theorems.hex_fb.hex_e3.Thm_P2M_GlobalTheory_CovHt_DeepOfSrc_mean_of_large__323eab2e0e9b
-- name    : P2M_GlobalTheory_CovHt_DeepOfSrc_mean_of_large__323eab2e0e9b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:00:28.350833+00:00
-- url     : https://prove2.me/theorems/fbe36c8f-46ae-58dc-b45c-1f4d0e605cda
-- title:
--   P2 M Global Theory Cov Ht Deep Of Src mean of large  323eab2e0e9b: P2 M Global Theory Cov Ht Deep Of Src mean of large  323eab2e0e9b
-- statement:
--   The P2 M Global Theory Cov Ht Deep Of Src mean of large  323eab2e0e9b construction uses the P2 M Global Theory Cov Ht Deep Of Src mean of large  323eab2e0e9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepStOfSrcSt.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeepStOfSrcSt.lean#L39-L52

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cd.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionaryStatement
import Definitions.hex_ed.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumFieldContainmentStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalSystemOfSiegelStatement
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_b6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivial
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeepStOfSrcSt
import Theorems.hex_b1.hex_7a.Thm_Formalism_MainNotions_GL3Theta_IsModel_toU
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b9.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.DeepOfSrc
open GlobalTheory.ShFam

theorem P2M_GlobalTheory_CovHt_DeepOfSrc_mean_of_large__323eab2e0e9b {C : ℝ} (hS : SrcAt C) (hx : SysExSt) (D D' : D7) (eR : D'.R = D.R) (e : HEq D'.host D.host)
    (A : Amb D) (Dw : Datum A.H) (l : Level A.H)
    (Xo : Moduli Dw l) (N : ℕ) (hN : Dw.p + Dw.q = N) (hq : Dw.q < Dw.p) (hq0 : 0 < Dw.q) (hf : 2 < D.R.f * (N - 1))
    (hg : ∀ p : ℕ, p.Prime → l.GoodAt p) (hz : zeta l.M' ∈ fieldLL D') (hL : GlobalTheory.CompRat.CurveOver A.H (fieldLL D') l.M')
    (hc : l.M'.primeFactors.card ≤ 15) :
    ∃ c' : Coeff l, c'.F = fieldLL D' ∧ ∃ U' : UnfFam Xo c' N (-D.host.xi0),
      MeanAll (fun σ => GlobalTheory.ThetaDictCompare.toU (U'.U σ)) (xiR D) (ell D) C := by sorry

alias «GlobalTheory».«CovHt».«DeepOfSrc».«mean_of_large'» := P2M_GlobalTheory_CovHt_DeepOfSrc_mean_of_large__323eab2e0e9b
