-- Prove2me | Theorems.hex_f3.hex_4d.Thm_GlobalTheory_StdPar_BlockCentreModel_hypotheses_inhabited
-- name    : GlobalTheory.StdPar.BlockCentreModel.hypotheses_inhabited
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:30:49.243466+00:00
-- url     : https://prove2.me/theorems/f34d4002-4219-55cc-a9a5-c2cf1febc517
-- title:
--   Block Centre Model: hypotheses inhabited
-- statement:
--   The Block Centre Model construction uses the hypotheses inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/InjectiveOfIsBlockEmb.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/InjectiveOfIsBlockEmb.lean#L60-L80

import Mathlib
import Definitions.hex_44.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviBlockCentreFinite_d841507d59ef167d
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_6e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockEmb
import Definitions.hex_ec.hex_c9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfIsBlockEmb_fa78b752f488469b
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.BlockCentreModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem GlobalTheory.StdPar.BlockCentreModel.hypotheses_inhabited : ∃ (F E : Type) (_ : Field F) (_ : NumberField F) (_ : Field E) (_ : NumberField E)
    (_ : IsTotallyComplex E) (_ : Algebra F E) (σ : E →ₐ[F] E) (J : Matrix (Fin 2) (Fin 2) E) (X Y : Matrix (Fin 2) (Fin 1) E)
    (K : Subgroup (GAd σ J)) (S : Finset (Fin 1)) (hl : 0 + 1 ≤ 1) (ι : GlobalTheory.CuspRep.GA E 1 →* GAd σ J) (φ : GAd σ J → ℂ)
    (f : GlobalTheory.CuspRep.Sm E 1), IsCMExt F E σ ∧ IsHermND σ J ∧ IsWittFrame σ J X Y ∧ IsMaxCpt σ J K ∧
      GlobalTheory.BlockForms.IsBlockEmb σ J X Y hl ι ∧ Function.Injective ι ∧
      (∀ j : Fin 1, 0 ≤ j.val → j.val + 1 < 0 + 1 → j ∉ S) ∧ (∃ k ∈ S, k.val + 1 = 0 + 1) ∧
      IsAutOn σ J X Y S K φ ∧ (∀ g₀ x, f.1 x = φ (ι x * g₀)) ∧ f ≠ 0 := by sorry
