-- Prove2me | Theorems.hex_e0.hex_df.Thm_GlobalTheory_T_heckeChar_trivial_on_congruenceUnitIdeles
-- name    : GlobalTheory.T.heckeChar_trivial_on_congruenceUnitIdeles
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:13.96759+00:00
-- url     : https://prove2.me/theorems/e0df3dba-426c-5653-94f1-146d064c3eca
-- title:
--   T: hecke Char trivial on congruence Unit Ideles
-- statement:
--   The T construction uses the hecke Char trivial on congruence Unit Ideles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharTrivialOnCongruenceUnitIdelesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharTrivialOnCongruenceUnitIdelesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharTrivialOnCongruenceUnitIdeles
import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_a1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteChars
import Definitions.hex_a2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharTrivialOnCongruenceUnitIdelesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeChar_trivial_on_congruenceUnitIdeles : ∀ (L : Type) [Field L] [NumberField L] (S : Set (HeightOneSpectrum (𝓞 L))) (N : ℕ) (ψ : Formalism.L2.Host.HChar L), (∀ k : Lˣ, ψ.inf k = 1) → (∀ v, v ∉ S → ψ.UnrAt v) → (∀ v ∈ S, ψ.LevelLe v N) → ∀ a ∈ GlobalTheory.LevelChars.levSub L S N, ψ.1 a = 1 := by sorry
