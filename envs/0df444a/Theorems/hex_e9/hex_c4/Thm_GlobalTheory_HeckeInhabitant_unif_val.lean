-- Prove2me | Theorems.hex_e9.hex_c4.Thm_GlobalTheory_HeckeInhabitant_unif_val
-- name    : GlobalTheory.HeckeInhabitant.unif_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:48.568221+00:00
-- url     : https://prove2.me/theorems/e9c423ef-6b58-5b49-90a6-de97497d3e8d
-- title:
--   Hecke Inhabitant: unif val
-- statement:
--   The Hecke Inhabitant construction uses the unif val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNontrivialHeckeChar.lean#L153-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsNontrivialHeckeChar.lean#L153-L183

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNontrivialHeckeChar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeInhabitant
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.HeckeInhabitant.unif_val {σ : E →ₐ[F] E} {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E}
    (hι : ∀ x, Φ (incA F E x) = algebraMap E _ x)
    (hint : ∀ y, finPart F E y ∈ intAE F E ↔ ∀ P, Valued.v (Φ y P) ≤ 1)
    {P : HeightOneSpectrum (𝓞 E)} {π : 𝓞 E} (hπ : P.asIdeal = Ideal.span {π}) {x : (AE F E)ˣ}
    (h : IsUnifIdele σ P x) (Q : HeightOneSpectrum (𝓞 E)) :
    Valued.v (Φ (x : AE F E) Q) = Q.valuation E (π : E) := by sorry
