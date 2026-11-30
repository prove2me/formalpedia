-- Prove2me | Theorems.hex_de.hex_70.Thm_GlobalTheory_TamOne_algebraMap_locAlg_tmul
-- name    : GlobalTheory.TamOne.algebraMap_locAlg_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:12.017408+00:00
-- url     : https://prove2.me/theorems/de700be9-23e2-5fef-8602-84cb3b4af01e
-- title:
--   Tam One: algebra Map loc Alg tmul
-- statement:
--   The Tam One construction uses the algebra Map loc Alg tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitaryConjugateTranspose.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitaryConjugateTranspose.lean#L10-L13

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_38.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.TamOne.algebraMap_locAlg_tmul (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (a : v.adicCompletionIntegers (maximalRealSubfield E)) :
    algebraMap (v.adicCompletionIntegers (maximalRealSubfield E)) (GlobalTheory.SelfDualGenus.LocAlg v) a =
      (a : Fv (maximalRealSubfield E) v) ⊗ₜ[maximalRealSubfield E] (1 : E) := by sorry
