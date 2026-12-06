-- Prove2me | Theorems.hex_f8.hex_c6.Thm_GlobalTheory_FinSupp_finDiv_finPart_mul
-- name    : GlobalTheory.FinSupp.finDiv_finPart_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:17:49.894407+00:00
-- url     : https://prove2.me/theorems/f8c61f04-2fe8-5674-8d8f-20f60903506a
-- title:
--   Fin Supp: fin Div fin Part mul
-- statement:
--   The Fin Supp construction uses the fin Div fin Part mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepRationalSupportCommonDenominator.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepRationalSupportCommonDenominator.lean#L17-L28

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinDiv
import Definitions.hex_3e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLatticeStatement
import Definitions.hex_0a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleMovedHeisenbergLatticePolynomialHeighStatement
import Definitions.hex_b0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedDenominatorStandardCharTrivialStatement
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalSupportCommonDenominator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinSupp

theorem GlobalTheory.FinSupp.finDiv_finPart_mul {F : Type} [Field F] [NumberField F] {N m : ℕ} {T : AF F} (hT : GlobalTheory.FinSupp.FinDiv F N ((m : AF F) * T))
    (a : 𝓞 F) : GlobalTheory.FinSupp.FinDiv F N (GlobalTheory.FinSupp.finPart F (algebraMap F (AF F) ((m : F) * (a : F))) * T) := by sorry
