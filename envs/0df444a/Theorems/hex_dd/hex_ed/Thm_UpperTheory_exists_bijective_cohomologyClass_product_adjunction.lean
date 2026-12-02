-- Prove2me | Theorems.hex_dd.hex_ed.Thm_UpperTheory_exists_bijective_cohomologyClass_product_adjunction
-- name    : UpperTheory.exists_bijective_cohomologyClass_product_adjunction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:44:11.213466+00:00
-- url     : https://prove2.me/theorems/ddeda961-1a3b-50e3-8ac2-2dcdc669eac2
-- title:
--   Upper Theory: exists bijective cohomology Class product adjunction
-- statement:
--   The Upper Theory construction uses the exists bijective cohomology Class product adjunction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsBijectiveCohomologyClassProductAdjunction.lean#L274-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsBijectiveCohomologyClassProductAdjunction.lean#L274-L289

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_15.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsBijectiveCohomologyClassProductAdjunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc

theorem UpperTheory.exists_bijective_cohomologyClass_product_adjunction :
    ∀ (R : Type) [CommRing R] (W : Scheme.{0}) (I : Cx R) (E : Spc) (n : ℤ),
        ∃ Θ : CohomologyClass ((chains R).obj E) (Bc W I) n →+ CohomologyClass ((chains R).obj (sch.obj W ⨯ E)) I n,
          Function.Bijective Θ ∧ ∀ γ : Cocycle ((chains R).obj E) (Bc W I) n,
            ∃ β : Cocycle ((chains R).obj (sch.obj W ⨯ E)) I n, Θ (CohomologyClass.mk γ) = CohomologyClass.mk β ∧
              ∀ (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (T : Scheme.{0}) (y : Sx (sch.obj W ⨯ E) p T),
                ev β.1 p s h T y = Sec.res (prod.lift (show T ⟶ W from y.map prod.fst) (𝟙 T))
                  (show Sec (I.X s) (W ⨯ T) from ev γ.1 p s h T (y.map prod.snd)) := by sorry
