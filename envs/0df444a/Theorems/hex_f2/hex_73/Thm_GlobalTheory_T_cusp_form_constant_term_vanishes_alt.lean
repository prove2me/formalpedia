-- Prove2me | Theorems.hex_f2.hex_73.Thm_GlobalTheory_T_cusp_form_constant_term_vanishes_alt
-- name    : GlobalTheory.T.cusp_form_constant_term_vanishes_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:02.157364+00:00
-- url     : https://prove2.me/theorems/f273ebf7-3d09-5e35-b21a-3fa838e3a7af
-- title:
--   T: cusp form constant term vanishes alt
-- statement:
--   The T construction uses the cusp form constant term vanishes alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormConstantTermVanishesAltBis.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormConstantTermVanishesAltBis.lean#L10-L17

import Mathlib
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspOnTranslCompact
import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishesAltBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cusp_form_constant_term_vanishes_alt : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ J X Y → ∀ (S : Finset (Fin r)) (K : Subgroup (GAd σ J)), K ≤ infPts σ J →
      ∀ ψ : GAd σ J → ℂ, GlobalTheory.StdPar.IsCuspOn σ J X Y S K ψ → ∀ C : Subgroup (GAd σ J), IsCompact (C : Set (GAd σ J)) →
        (∀ y ∈ C, ofInf σ J (projInf σ J y) ∈ K) →
        (∀ y ∈ C, GlobalTheory.StdPar.IsCuspOn σ J X Y S K (fun g => ψ (g * y))) ∧
          FiniteDimensional ℂ (Submodule.span ℂ {f : GAd σ J → ℂ | ∃ y ∈ C, f = fun g => ψ (g * y)}) := by sorry
