-- Prove2me | Theorems.hex_e1.hex_4f.Thm_GlobalTheory_SplitFullyNorm_exists_prime_absNorm_eq_of_splitsFully
-- name    : GlobalTheory.SplitFullyNorm.exists_prime_absNorm_eq_of_splitsFully
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:42:28.715152+00:00
-- url     : https://prove2.me/theorems/e14fd895-7100-59a4-8c6e-5424b268126d
-- title:
--   Split Fully Norm: exists prime abs Norm eq of splits Fully
-- statement:
--   The Split Fully Norm construction uses the exists prime abs Norm eq of splits Fully property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPrimeDegreeOne.lean#L8-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPrimeDegreeOne.lean#L8-L74

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_46.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPrimeDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory GlobalTheory.SplitFullyNorm

theorem GlobalTheory.SplitFullyNorm.exists_prime_absNorm_eq_of_splitsFully (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (W : HeightOneSpectrum (𝓞 E)) (h : SplitsFully E (W.under (𝓞 F))) :
    ∃ p : ℕ, p.Prime ∧ Ideal.absNorm W.asIdeal = p ∧ (p : 𝓞 E) ∉ W.asIdeal ^ 2 := by sorry
