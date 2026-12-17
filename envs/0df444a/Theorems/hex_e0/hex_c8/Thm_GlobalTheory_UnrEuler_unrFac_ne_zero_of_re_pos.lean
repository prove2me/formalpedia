-- Prove2me | Theorems.hex_e0.hex_c8.Thm_GlobalTheory_UnrEuler_unrFac_ne_zero_of_re_pos
-- name    : GlobalTheory.UnrEuler.unrFac_ne_zero_of_re_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:57.675763+00:00
-- url     : https://prove2.me/theorems/e0c8d759-e08b-5e9a-b14d-f0e6ce39e11b
-- title:
--   Unr Euler: unr Fac ne zero of re pos
-- statement:
--   The Unr Euler construction uses the unr Fac ne zero of re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedFactorNeZero.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedFactorNeZero.lean#L27-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_54.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinVac
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorNeZero
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory GlobalTheory.UnrEuler

theorem GlobalTheory.UnrEuler.unrFac_ne_zero_of_re_pos {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (ν : Chr F E) (𝔞 : FractionalIdeal (𝓞 E)⁰ E) {s : ℂ} (hs : 0 < s.re) (v : HeightOneSpectrum (𝓞 F)) :
    unrFac ν 𝔞 s v ≠ 0 := by sorry
