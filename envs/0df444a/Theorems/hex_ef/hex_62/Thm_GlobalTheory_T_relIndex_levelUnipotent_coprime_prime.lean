-- Prove2me | Theorems.hex_ef.hex_62.Thm_GlobalTheory_T_relIndex_levelUnipotent_coprime_prime
-- name    : GlobalTheory.T.relIndex_levelUnipotent_coprime_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:36:15.947646+00:00
-- url     : https://prove2.me/theorems/ef624c19-7aac-595e-8576-b4b1b59d4a26
-- title:
--   T: rel Index level Unipotent coprime prime
-- statement:
--   The T construction uses the rel Index level Unipotent coprime prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrimeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelIndexLevelUnipotentCoprimePrimeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_52.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relIndex_levelUnipotent_coprime_prime : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (s : SplitPlace L) (r p : ℕ) (H : Subgroup (GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L)))), p.Prime → s.Above p → r ≤ n → (∀ g, g ∈ H ↔ NG.UniRT s r g) → Nat.Coprime (H.relIndex (Formalism.UG.GLint (Fin n) (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring)) p := by sorry
