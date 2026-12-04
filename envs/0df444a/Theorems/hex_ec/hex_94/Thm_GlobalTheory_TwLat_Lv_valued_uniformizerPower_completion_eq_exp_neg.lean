-- Prove2me | Theorems.hex_ec.hex_94.Thm_GlobalTheory_TwLat_Lv_valued_uniformizerPower_completion_eq_exp_neg
-- name    : GlobalTheory.TwLat.Lv.valued_uniformizerPower_completion_eq_exp_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:41:56.49373+00:00
-- url     : https://prove2.me/theorems/ec94eeb5-4ccf-557f-a523-7e55badbabf6
-- title:
--   Lv: valued uniformizer Power completion eq exp neg
-- statement:
--   The Lv construction uses the valued uniformizer Power completion eq exp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalCongruenceLevelIffLatticeStable.lean#L76-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalCongruenceLevelIffLatticeStable.lean#L76-L91

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_81.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceLevelIffLatticeStable
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat GlobalTheory.TwLat.Lv
open IsDedekindDomain.HeightOneSpectrum

theorem GlobalTheory.TwLat.Lv.valued_uniformizerPower_completion_eq_exp_neg {E : Type} [Field E] [NumberField E] {w : Pl E} {K : GlobalTheory.UnitLemma.UQ}
    (e : K.E ≃+* w.adicCompletion E) (hval : ∀ x, GlobalTheory.UnitLemma.val K.O x = ordL (e x)) (t : K.O) (k : ℕ)
    (ht : t ≠ 0) (hk : GlobalTheory.UnitLemma.val K.O (algebraMap K.O K.E t) = k) :
    Valued.v (e (algebraMap K.O K.E t)) = WithZero.exp (-(k : ℤ)) := by sorry
