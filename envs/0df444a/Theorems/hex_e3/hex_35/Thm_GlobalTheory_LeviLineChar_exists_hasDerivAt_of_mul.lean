-- Prove2me | Theorems.hex_e3.hex_35.Thm_GlobalTheory_LeviLineChar_exists_hasDerivAt_of_mul
-- name    : GlobalTheory.LeviLineChar.exists_hasDerivAt_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:59:24.55589+00:00
-- url     : https://prove2.me/theorems/e335ab4b-78a4-59de-9143-3d941446dbd3
-- title:
--   Levi Line Char: exists has Deriv At of mul
-- statement:
--   The Levi Line Char construction uses the exists has Deriv At of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLineDerivativeExists.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLineDerivativeExists.lean#L16-L47

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParaSpan
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineDerivativeExists
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviLineChar

theorem GlobalTheory.LeviLineChar.exists_hasDerivAt_of_mul {g : ℝ → ℂ} (hg : Continuous g) (h0 : g 0 = 1)
    (hm : ∀ s u, g (s + u) = g s * g u) (x : ℝ) : ∃ c, HasDerivAt g c x := by sorry
