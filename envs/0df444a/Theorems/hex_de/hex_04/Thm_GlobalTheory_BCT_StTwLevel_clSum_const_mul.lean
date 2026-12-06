-- Prove2me | Theorems.hex_de.hex_04.Thm_GlobalTheory_BCT_StTwLevel_clSum_const_mul
-- name    : GlobalTheory.BCT.StTwLevel.clSum_const_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:59:17.888581+00:00
-- url     : https://prove2.me/theorems/de04e55a-435f-5b15-ac10-fa86a69ce749
-- title:
--   St Tw Level: cl Sum const mul
-- statement:
--   The St Tw Level construction uses the cl Sum const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalIntegralIntegralNormCongruen.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalIntegralIntegralNormCongruen.lean#L40-L47

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_3a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalProduct
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.StTwLevel

theorem GlobalTheory.BCT.StTwLevel.clSum_const_mul {G : Type} [Group G] [TopologicalSpace G] (θ : G →* G) (K : Subgroup G) (S : Set G)
    (wt : G → ℂ) (c : ℂ) (f : G → ℂ) : clSum θ K S wt (fun x => c * f x) = c * clSum θ K S wt f := by sorry
