-- Prove2me | Theorems.hex_e1.hex_77.Thm_UpperTheory_V_Th_Det_finDet
-- name    : UpperTheory.V.Th.Det.finDet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T16:43:38.435844+00:00
-- url     : https://prove2.me/theorems/e177553d-1987-56c6-9038-4c6b376fafd8
-- title:
--   Det: fin Det
-- statement:
--   The Det construction uses the fin Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CharacteristicPolynomials/FinDet.lean#L5-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/CharacteristicPolynomials/FinDet.lean#L5-L26

import Definitions.hex_5a.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_OrdZero
import Definitions.hex_fe.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_CharacteristicPolynomials_FinDet
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.HV UpperTheory.V.Alg GlobalTheory.GalOfCusp

theorem UpperTheory.V.Th.Det.finDet :
    ∀ {K V S ι : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (f : S → ι → V →ₗ[K] K), ∃ T : Finset S, ∀ v : V, (∀ s ∈ T, ∀ i, f s i v = 0) → ∀ s i, f s i v = 0 := by sorry
