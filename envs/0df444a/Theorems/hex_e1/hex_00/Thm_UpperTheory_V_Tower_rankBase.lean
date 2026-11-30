-- Prove2me | Theorems.hex_e1.hex_00.Thm_UpperTheory_V_Tower_rankBase
-- name    : UpperTheory.V.Tower.rankBase
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:02:09.031348+00:00
-- url     : https://prove2.me/theorems/e10084fb-b205-5d4e-85d4-e054cf99d235
-- title:
--   Tower: rank Base
-- statement:
--   The Tower construction uses the rank Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/RankBase.lean#L56-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/RankBase.lean#L56-L73

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_ee.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbFam
import Definitions.hex_2c.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_GalTransport
import Definitions.hex_05.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_DinfTransport
import Definitions.hex_55.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower

theorem UpperTheory.V.Tower.rankBase :
    (∀ (k L Ω : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Field Ω] [Algebra k L] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω] [IsAlgClosure k Ω] [IsAlgClosure L Ω] (l : ℕ) [Fact l.Prime] (N : ℕ) (U : Subgroup (G k Ω)), cycU l U = cycU l (galOf k L Ω) → xRank l N U = rankN l L N) ∧
        (∀ (l : ℕ) [Fact l.Prime] (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] (N : ℕ), Nonempty (L ≃+* L') → rankN l L N = rankN l L' N) ∧
        ∀ (l : ℕ) [Fact l.Prime] (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (n N : ℕ), IsCyclotomicExtension {l ^ n} L L' → rankN l L' N = rankN l L N := by sorry
